#include <mod/amlmod.h>
#include <mod/logger.h>
#include <mod/config.h>
#include <aml-psdk/game_sa/base/Timer.h>
#include <aml-psdk/game_sa/entity/PlayerPed.h>
#include <cmath>
#include <cstring>
#include <algorithm>
#include <vector>
#include <aml-psdk/game_sa/Events.h>
#include <aml-psdk/renderware/RwRender.h>
#include <aml-psdk/gta_base/DrawVertices.h>
MYMODCFG(com.citrus.snowtrails, SnowTrails Android, 0.2, CitrusMaxima18)
NEEDGAME(com.rockstargames.gtasa)

struct Vec3 { float x, y, z; };

// ===== Setting ringan =====
static const int   GRID = 96;
static const float RADIUS = 24.0f;        // meter di sekitar player
static const float DEPTH = 0.25f;         // 25 cm
static const float TRACK_SECONDS = 25.0f; // jejak hilang dalam 25 detik
static const int   MAX_CAR_SNOW = 8;

static float g_Height[GRID][GRID];
static bool  g_Dirty[GRID][GRID];
static int   g_DirtyList[8192];
static int   g_DirtyCount = 0;
static Vec3  g_Center{0,0,0};
static Vec3 g_LastPos{0,0,0};
static bool  g_Init = false;
static unsigned int g_LastLog = 0;

static void ResetSnow()
{
    for(int y=0;y<GRID;y++)
        for(int x=0;x<GRID;x++)
        {
            g_Height[y][x] = 1.0f;
            g_Dirty[y][x] = false;
        }
    g_DirtyCount = 0;
    g_Init = true;
}

static void MarkDirty(int x, int y)
{
    if(g_Dirty[y][x]) return;
    if(g_DirtyCount >= 8192) return;
    g_Dirty[y][x] = true;
    g_DirtyList[g_DirtyCount++] = y * GRID + x;
}

// Tekan salju, tepi halus pakai falloff cos
static void Stamp(Vec3 pos, float radius, float strength)
{
    float cell = (RADIUS * 2.0f) / GRID;
    int cx = int(((pos.x - g_Center.x) + RADIUS) / cell);
    int cy = int(((pos.y - g_Center.y) + RADIUS) / cell);
    int r = std::max(1, int(radius / cell));

    for(int y=cy-r;y<=cy+r;y++) for(int x=cx-r;x<=cx+r;x++)
    {
        if(x<0||y<0||x>=GRID||y>=GRID) continue;
        float dx=(x-cx)*cell, dy=(y-cy)*cell;
        float d=sqrtf(dx*dx+dy*dy)/radius;
        if(d>1.0f) continue;
        float falloff = cosf(d * 1.5707f);
        float before = g_Height[y][x];
        g_Height[y][x] = std::max(0.0f, before - strength*falloff);
        if(g_Height[y][x] < before) MarkDirty(x,y);
    }
}

// Jejak nyambung: stamp di antara posisi lama dan baru
// Ini kunci bekas ban smooth pas mobil kencang
static void StampLine(Vec3 from, Vec3 to, float radius, float strength)
{
    float dx=to.x-from.x, dy=to.y-from.y;
    float dist=sqrtf(dx*dx+dy*dy);
    int steps = std::max(1, int(dist / (radius*0.5f)));
    if(steps > 16) steps = 16;
    for(int i=0;i<=steps;i++)
    {
        float t = float(i)/float(steps);
        Stamp({from.x+dx*t, from.y+dy*t, to.z}, radius, strength);
    }
}

// Refill cuma sel yang pernah keinjak, bukan 9216 sel tiap frame
static void UpdateRefill(float dt)
{
    float add = dt / TRACK_SECONDS;
    for(int i=0;i<g_DirtyCount;)
    {
        int idx=g_DirtyList[i], x=idx%GRID, y=idx/GRID;
        g_Height[y][x]=std::min(1.0f, g_Height[y][x]+add);
        if(g_Height[y][x]>=1.0f)
        {
            g_Dirty[y][x]=false;
            g_DirtyList[i]=g_DirtyList[--g_DirtyCount];
        }
        else i++;
    }
}

// Geser heightmap ngikutin player
static void FollowPlayer(Vec3 p)
{
    float cell=(RADIUS*2.0f)/GRID;
    int sx=int((p.x-g_Center.x)/cell);
    int sy=int((p.y-g_Center.y)/cell);
    if(abs(sx)<6 && abs(sy)<6) return;

    static float tmpH[GRID][GRID];
    static bool tmpD[GRID][GRID];
    for(int y=0;y<GRID;y++) for(int x=0;x<GRID;x++)
    {
        int ox=x+sx, oy=y+sy;
        bool inside=(ox>=0&&oy>=0&&ox<GRID&&oy<GRID);
        tmpH[y][x]=inside?g_Height[oy][ox]:1.0f;
        tmpD[y][x]=inside?g_Dirty[oy][ox]:false;
    }
    memcpy(g_Height,tmpH,sizeof(g_Height));
    memcpy(g_Dirty,tmpD,sizeof(g_Dirty));
    g_Center.x+=sx*cell;
    g_Center.y+=sy*cell;

    // bangun ulang daftar dirty setelah geser
    g_DirtyCount=0;
    for(int y=0;y<GRID;y++) for(int x=0;x<GRID;x++)
        if(g_Dirty[y][x] && g_DirtyCount<8192)
            g_DirtyList[g_DirtyCount++]=y*GRID+x;
}

// ===== Salju di mobil, kompatibel carpack =====
struct BoundingBox { Vec3 min, max; };
struct CarSnow { void* vehicle; float amount; float stillTime; };
static std::vector<CarSnow> g_Cars;

static void UpdateCarSnow(void* veh, float speed, float dt)
{
    CarSnow* c=nullptr;
    for(auto &it:g_Cars) if(it.vehicle==veh) c=&it;
    if(!c)
    {
        if((int)g_Cars.size()>=MAX_CAR_SNOW) return;
        g_Cars.push_back({veh,0,0});
        c=&g_Cars.back();
    }
    if(speed<0.5f)
    {
        c->stillTime+=dt;
        if(c->stillTime>10.0f)
            c->amount=std::min(1.0f,c->amount+dt/60.0f);
    }
    else
    {
        c->stillTime=0;
        c->amount=std::max(0.0f,c->amount-dt*speed*0.02f);
    }
}

// 3 patch: bagasi, atap, kap. Proporsi dari bounding box,
// jadi Skyline/Supra/RX-7 hasil mod tetap pas.
static void BuildCarSnow(const BoundingBox& bb,float amount,
                         std::vector<Vec3>& out)
{
    if(amount<=0.01f) return;
    float length=bb.max.y-bb.min.y;
    float width=bb.max.x-bb.min.x;
    // batasi tinggi biar GT wing JDM nggak bikin salju melayang
    float roofZ=std::min(bb.max.z, bb.min.z+length*0.32f);
    float height=roofZ-bb.min.z;
    float thick=amount*0.24f;

    struct Patch{float y0,y1,z,w;};
    Patch patches[]={{0.06f,0.30f,0.72f,0.82f},
                     {0.34f,0.66f,1.00f,0.78f},
                     {0.70f,0.96f,0.68f,0.86f}};
    for(auto &p:patches)
    {
        float x0=-width*0.5f*p.w, x1=width*0.5f*p.w;
        float y0=bb.min.y+length*p.y0, y1=bb.min.y+length*p.y1;
        float z=bb.min.z+height*p.z+thick;
        out.push_back({x0,y0,z}); out.push_back({x1,y0,z}); out.push_back({x1,y1,z});
        out.push_back({x0,y0,z}); out.push_back({x1,y1,z}); out.push_back({x0,y1,z});
    }
}

DECL_HOOKv(CTimer__Update)
{
    CTimer__Update();
    if(!g_Init) ResetSnow();
    UpdateRefill(1.0f/60.0f);

    CPlayerPed* ped = FindPlayerPed(-1);
    if(ped)
    {
        CVector p = ped->GetPosition();
        Vec3 pos{p.x, p.y, p.z};
        if(fabsf(pos.x-g_Center.x)>100.0f || fabsf(pos.y-g_Center.y)>100.0f)
        {
            g_Center = pos;
            ResetSnow();
            g_LastPos = pos;
        }
        FollowPlayer(pos);
        StampLine(g_LastPos, pos, 0.28f, 0.06f);
        g_LastPos = pos;

        unsigned int now=CTimer::m_snTimeInMilliseconds;
        if(now-g_LastLog>5000)
        {
            g_LastLog=now;
            logger->Info("CJ %.1f %.1f %.1f dirty=%d", p.x, p.y, p.z, g_DirtyCount);
        }
    }
}
static RwIm3DVertex g_Verts[GRID*GRID*6];
void DrawSnow()
{
    int n=0;
    float cell=(RADIUS*2.0f)/GRID;
    for(int iy=0;iy<GRID;iy++) for(int ix=0;ix<GRID;ix++)
    {
        if(!g_Dirty[iy][ix]) continue;
        float d=1.0f-g_Height[iy][ix];
        if(d<0.01f) continue;
        float x0=g_Center.x-RADIUS+ix*cell;
        float y0=g_Center.y-RADIUS+iy*cell;
        float z=g_Center.z+0.02f-d*0.05f;
        unsigned char s=(unsigned char)(215-d*120);
        float px[4]={x0,x0+cell,x0+cell,x0};
        float py[4]={y0,y0,y0+cell,y0+cell};
        int idx[6]={0,1,2,0,2,3};
        for(int k=0;k<6;k++)
        {
            RwIm3DVertex& v=g_Verts[n++];
            v.x=px[idx[k]]; v.y=py[idx[k]]; v.z=z;
            v.r=s; v.g=s; v.b=255; v.a=190;
        }
    }
    if(!n) return;
    RwRenderStateSet(rwRENDERSTATETEXTURERASTER,nullptr);
    RwRenderStateSet(rwRENDERSTATEVERTEXALPHAENABLE,(void*)1);
    if(RwIm3DTransform(g_Verts,n,nullptr,rwIM3D_VERTEXXYZ|rwIM3D_VERTEXRGBA))
    {
        RwIm3DRenderPrimitive(rwPRIMTYPETRILIST);
        RwIm3DEnd();
    }
}
ON_MOD_LOAD()
{
    logger->SetTag("SnowTrails");
    logger->Info("SnowTrails 0.2 loaded, grid=%d radius=%f",GRID,RADIUS);
    HOOK(CTimer__Update, CTimer::Update);
    Events::drawingEvent += DrawSnow;
}
