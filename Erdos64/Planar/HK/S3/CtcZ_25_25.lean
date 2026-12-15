/-
Erdős Problem 64 for cubic planar graphs: the pair (25,25) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_pairgen.py`; trees from the emitter `P2525/scripts/p2525_gen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_25_25_p01
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p02
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p03
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p04
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p05
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p06
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p07
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p08
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p09
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p10
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p11
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p12
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p13
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p14
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p15
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p16
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p17
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p18
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p19
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p20
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p21
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p22
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p23
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p24
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p25
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p26
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p27
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p28
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p29
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p30
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p31
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p32
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p33
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p34
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p35
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p36
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p37
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p38
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p39
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p40
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p41
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p42
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p43
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p44
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p45
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p46
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p47
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p48
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p49
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p50
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p51
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p52
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p53
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p54
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p55
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p56
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p57
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p58
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p59
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p60
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p61
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p62
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p63
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p64
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p65
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p66
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p67
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p68
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p69
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p70
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p71
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p72
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p73
public import Erdos64.Planar.HK.S3.CtcZ_25_25_p74
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_25_25_c01 : List CRun := ctcZ_25_25_g001 ++ ctcZ_25_25_g002 ++ ctcZ_25_25_g003 ++ ctcZ_25_25_g004 ++ ctcZ_25_25_g005 ++ ctcZ_25_25_g006 ++ ctcZ_25_25_g007 ++ ctcZ_25_25_g008 ++ ctcZ_25_25_g009 ++ ctcZ_25_25_g010 ++ ctcZ_25_25_g011 ++ ctcZ_25_25_g012 ++ ctcZ_25_25_g013 ++ ctcZ_25_25_g014 ++ ctcZ_25_25_g015 ++ ctcZ_25_25_g016 ++ ctcZ_25_25_g017 ++ ctcZ_25_25_g018 ++ ctcZ_25_25_g019 ++ ctcZ_25_25_g020 ++ ctcZ_25_25_g021 ++ ctcZ_25_25_g022 ++ ctcZ_25_25_g023 ++ ctcZ_25_25_g024 ++ ctcZ_25_25_g025 ++ ctcZ_25_25_g026 ++ ctcZ_25_25_g027 ++ ctcZ_25_25_g028 ++ ctcZ_25_25_g029 ++ ctcZ_25_25_g030 ++ ctcZ_25_25_g031 ++ ctcZ_25_25_g032

theorem ctcZ_25_25_c01_ok : (ctcZ_25_25_c01).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c01, List.all_append, ctcZ_25_25_g001_ok, ctcZ_25_25_g002_ok, ctcZ_25_25_g003_ok, ctcZ_25_25_g004_ok, ctcZ_25_25_g005_ok, ctcZ_25_25_g006_ok, ctcZ_25_25_g007_ok, ctcZ_25_25_g008_ok, ctcZ_25_25_g009_ok, ctcZ_25_25_g010_ok, ctcZ_25_25_g011_ok, ctcZ_25_25_g012_ok, ctcZ_25_25_g013_ok, ctcZ_25_25_g014_ok, ctcZ_25_25_g015_ok, ctcZ_25_25_g016_ok, ctcZ_25_25_g017_ok, ctcZ_25_25_g018_ok, ctcZ_25_25_g019_ok, ctcZ_25_25_g020_ok, ctcZ_25_25_g021_ok, ctcZ_25_25_g022_ok, ctcZ_25_25_g023_ok, ctcZ_25_25_g024_ok, ctcZ_25_25_g025_ok, ctcZ_25_25_g026_ok, ctcZ_25_25_g027_ok, ctcZ_25_25_g028_ok, ctcZ_25_25_g029_ok, ctcZ_25_25_g030_ok, ctcZ_25_25_g031_ok, ctcZ_25_25_g032_ok, Bool.and_self]

def ctcZ_25_25_c02 : List CRun := ctcZ_25_25_g033 ++ ctcZ_25_25_g034 ++ ctcZ_25_25_g035 ++ ctcZ_25_25_g036 ++ ctcZ_25_25_g037 ++ ctcZ_25_25_g038 ++ ctcZ_25_25_g039 ++ ctcZ_25_25_g040 ++ ctcZ_25_25_g041 ++ ctcZ_25_25_g042 ++ ctcZ_25_25_g043 ++ ctcZ_25_25_g044 ++ ctcZ_25_25_g045 ++ ctcZ_25_25_g046 ++ ctcZ_25_25_g047 ++ ctcZ_25_25_g048 ++ ctcZ_25_25_g049 ++ ctcZ_25_25_g050 ++ ctcZ_25_25_g051 ++ ctcZ_25_25_g052 ++ ctcZ_25_25_g053 ++ ctcZ_25_25_g054 ++ ctcZ_25_25_g055 ++ ctcZ_25_25_g056 ++ ctcZ_25_25_g057 ++ ctcZ_25_25_g058 ++ ctcZ_25_25_g059 ++ ctcZ_25_25_g060 ++ ctcZ_25_25_g061 ++ ctcZ_25_25_g062 ++ ctcZ_25_25_g063 ++ ctcZ_25_25_g064

theorem ctcZ_25_25_c02_ok : (ctcZ_25_25_c02).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c02, List.all_append, ctcZ_25_25_g033_ok, ctcZ_25_25_g034_ok, ctcZ_25_25_g035_ok, ctcZ_25_25_g036_ok, ctcZ_25_25_g037_ok, ctcZ_25_25_g038_ok, ctcZ_25_25_g039_ok, ctcZ_25_25_g040_ok, ctcZ_25_25_g041_ok, ctcZ_25_25_g042_ok, ctcZ_25_25_g043_ok, ctcZ_25_25_g044_ok, ctcZ_25_25_g045_ok, ctcZ_25_25_g046_ok, ctcZ_25_25_g047_ok, ctcZ_25_25_g048_ok, ctcZ_25_25_g049_ok, ctcZ_25_25_g050_ok, ctcZ_25_25_g051_ok, ctcZ_25_25_g052_ok, ctcZ_25_25_g053_ok, ctcZ_25_25_g054_ok, ctcZ_25_25_g055_ok, ctcZ_25_25_g056_ok, ctcZ_25_25_g057_ok, ctcZ_25_25_g058_ok, ctcZ_25_25_g059_ok, ctcZ_25_25_g060_ok, ctcZ_25_25_g061_ok, ctcZ_25_25_g062_ok, ctcZ_25_25_g063_ok, ctcZ_25_25_g064_ok, Bool.and_self]

def ctcZ_25_25_c03 : List CRun := ctcZ_25_25_g065 ++ ctcZ_25_25_g066 ++ ctcZ_25_25_g067 ++ ctcZ_25_25_g068 ++ ctcZ_25_25_g069 ++ ctcZ_25_25_g070 ++ ctcZ_25_25_g071 ++ ctcZ_25_25_g072 ++ ctcZ_25_25_g073 ++ ctcZ_25_25_g074 ++ ctcZ_25_25_g075 ++ ctcZ_25_25_g076 ++ ctcZ_25_25_g077 ++ ctcZ_25_25_g078 ++ ctcZ_25_25_g079 ++ ctcZ_25_25_g080 ++ ctcZ_25_25_g081 ++ ctcZ_25_25_g082 ++ ctcZ_25_25_g083 ++ ctcZ_25_25_g084 ++ ctcZ_25_25_g085 ++ ctcZ_25_25_g086 ++ ctcZ_25_25_g087 ++ ctcZ_25_25_g088 ++ ctcZ_25_25_g089 ++ ctcZ_25_25_g090 ++ ctcZ_25_25_g091 ++ ctcZ_25_25_g092 ++ ctcZ_25_25_g093 ++ ctcZ_25_25_g094 ++ ctcZ_25_25_g095 ++ ctcZ_25_25_g096

theorem ctcZ_25_25_c03_ok : (ctcZ_25_25_c03).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c03, List.all_append, ctcZ_25_25_g065_ok, ctcZ_25_25_g066_ok, ctcZ_25_25_g067_ok, ctcZ_25_25_g068_ok, ctcZ_25_25_g069_ok, ctcZ_25_25_g070_ok, ctcZ_25_25_g071_ok, ctcZ_25_25_g072_ok, ctcZ_25_25_g073_ok, ctcZ_25_25_g074_ok, ctcZ_25_25_g075_ok, ctcZ_25_25_g076_ok, ctcZ_25_25_g077_ok, ctcZ_25_25_g078_ok, ctcZ_25_25_g079_ok, ctcZ_25_25_g080_ok, ctcZ_25_25_g081_ok, ctcZ_25_25_g082_ok, ctcZ_25_25_g083_ok, ctcZ_25_25_g084_ok, ctcZ_25_25_g085_ok, ctcZ_25_25_g086_ok, ctcZ_25_25_g087_ok, ctcZ_25_25_g088_ok, ctcZ_25_25_g089_ok, ctcZ_25_25_g090_ok, ctcZ_25_25_g091_ok, ctcZ_25_25_g092_ok, ctcZ_25_25_g093_ok, ctcZ_25_25_g094_ok, ctcZ_25_25_g095_ok, ctcZ_25_25_g096_ok, Bool.and_self]

def ctcZ_25_25_c04 : List CRun := ctcZ_25_25_g097 ++ ctcZ_25_25_g098 ++ ctcZ_25_25_g099 ++ ctcZ_25_25_g100 ++ ctcZ_25_25_g101 ++ ctcZ_25_25_g102 ++ ctcZ_25_25_g103 ++ ctcZ_25_25_g104 ++ ctcZ_25_25_g105 ++ ctcZ_25_25_g106 ++ ctcZ_25_25_g107 ++ ctcZ_25_25_g108 ++ ctcZ_25_25_g109 ++ ctcZ_25_25_g110 ++ ctcZ_25_25_g111 ++ ctcZ_25_25_g112 ++ ctcZ_25_25_g113 ++ ctcZ_25_25_g114 ++ ctcZ_25_25_g115 ++ ctcZ_25_25_g116 ++ ctcZ_25_25_g117 ++ ctcZ_25_25_g118 ++ ctcZ_25_25_g119 ++ ctcZ_25_25_g120 ++ ctcZ_25_25_g121 ++ ctcZ_25_25_g122 ++ ctcZ_25_25_g123 ++ ctcZ_25_25_g124 ++ ctcZ_25_25_g125 ++ ctcZ_25_25_g126 ++ ctcZ_25_25_g127 ++ ctcZ_25_25_g128

theorem ctcZ_25_25_c04_ok : (ctcZ_25_25_c04).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c04, List.all_append, ctcZ_25_25_g097_ok, ctcZ_25_25_g098_ok, ctcZ_25_25_g099_ok, ctcZ_25_25_g100_ok, ctcZ_25_25_g101_ok, ctcZ_25_25_g102_ok, ctcZ_25_25_g103_ok, ctcZ_25_25_g104_ok, ctcZ_25_25_g105_ok, ctcZ_25_25_g106_ok, ctcZ_25_25_g107_ok, ctcZ_25_25_g108_ok, ctcZ_25_25_g109_ok, ctcZ_25_25_g110_ok, ctcZ_25_25_g111_ok, ctcZ_25_25_g112_ok, ctcZ_25_25_g113_ok, ctcZ_25_25_g114_ok, ctcZ_25_25_g115_ok, ctcZ_25_25_g116_ok, ctcZ_25_25_g117_ok, ctcZ_25_25_g118_ok, ctcZ_25_25_g119_ok, ctcZ_25_25_g120_ok, ctcZ_25_25_g121_ok, ctcZ_25_25_g122_ok, ctcZ_25_25_g123_ok, ctcZ_25_25_g124_ok, ctcZ_25_25_g125_ok, ctcZ_25_25_g126_ok, ctcZ_25_25_g127_ok, ctcZ_25_25_g128_ok, Bool.and_self]

def ctcZ_25_25_c05 : List CRun := ctcZ_25_25_g129 ++ ctcZ_25_25_g130 ++ ctcZ_25_25_g131 ++ ctcZ_25_25_g132 ++ ctcZ_25_25_g133 ++ ctcZ_25_25_g134 ++ ctcZ_25_25_g135 ++ ctcZ_25_25_g136 ++ ctcZ_25_25_g137 ++ ctcZ_25_25_g138 ++ ctcZ_25_25_g139 ++ ctcZ_25_25_g140 ++ ctcZ_25_25_g141 ++ ctcZ_25_25_g142 ++ ctcZ_25_25_g143 ++ ctcZ_25_25_g144 ++ ctcZ_25_25_g145 ++ ctcZ_25_25_g146 ++ ctcZ_25_25_g147 ++ ctcZ_25_25_g148 ++ ctcZ_25_25_g149 ++ ctcZ_25_25_g150 ++ ctcZ_25_25_g151 ++ ctcZ_25_25_g152 ++ ctcZ_25_25_g153 ++ ctcZ_25_25_g154 ++ ctcZ_25_25_g155 ++ ctcZ_25_25_g156 ++ ctcZ_25_25_g157 ++ ctcZ_25_25_g158 ++ ctcZ_25_25_g159 ++ ctcZ_25_25_g160

theorem ctcZ_25_25_c05_ok : (ctcZ_25_25_c05).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c05, List.all_append, ctcZ_25_25_g129_ok, ctcZ_25_25_g130_ok, ctcZ_25_25_g131_ok, ctcZ_25_25_g132_ok, ctcZ_25_25_g133_ok, ctcZ_25_25_g134_ok, ctcZ_25_25_g135_ok, ctcZ_25_25_g136_ok, ctcZ_25_25_g137_ok, ctcZ_25_25_g138_ok, ctcZ_25_25_g139_ok, ctcZ_25_25_g140_ok, ctcZ_25_25_g141_ok, ctcZ_25_25_g142_ok, ctcZ_25_25_g143_ok, ctcZ_25_25_g144_ok, ctcZ_25_25_g145_ok, ctcZ_25_25_g146_ok, ctcZ_25_25_g147_ok, ctcZ_25_25_g148_ok, ctcZ_25_25_g149_ok, ctcZ_25_25_g150_ok, ctcZ_25_25_g151_ok, ctcZ_25_25_g152_ok, ctcZ_25_25_g153_ok, ctcZ_25_25_g154_ok, ctcZ_25_25_g155_ok, ctcZ_25_25_g156_ok, ctcZ_25_25_g157_ok, ctcZ_25_25_g158_ok, ctcZ_25_25_g159_ok, ctcZ_25_25_g160_ok, Bool.and_self]

def ctcZ_25_25_c06 : List CRun := ctcZ_25_25_g161 ++ ctcZ_25_25_g162 ++ ctcZ_25_25_g163 ++ ctcZ_25_25_g164 ++ ctcZ_25_25_g165 ++ ctcZ_25_25_g166 ++ ctcZ_25_25_g167 ++ ctcZ_25_25_g168 ++ ctcZ_25_25_g169 ++ ctcZ_25_25_g170 ++ ctcZ_25_25_g171 ++ ctcZ_25_25_g172 ++ ctcZ_25_25_g173 ++ ctcZ_25_25_g174 ++ ctcZ_25_25_g175 ++ ctcZ_25_25_g176 ++ ctcZ_25_25_g177 ++ ctcZ_25_25_g178 ++ ctcZ_25_25_g179 ++ ctcZ_25_25_g180 ++ ctcZ_25_25_g181 ++ ctcZ_25_25_g182 ++ ctcZ_25_25_g183 ++ ctcZ_25_25_g184 ++ ctcZ_25_25_g185 ++ ctcZ_25_25_g186 ++ ctcZ_25_25_g187 ++ ctcZ_25_25_g188 ++ ctcZ_25_25_g189 ++ ctcZ_25_25_g190 ++ ctcZ_25_25_g191 ++ ctcZ_25_25_g192

theorem ctcZ_25_25_c06_ok : (ctcZ_25_25_c06).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c06, List.all_append, ctcZ_25_25_g161_ok, ctcZ_25_25_g162_ok, ctcZ_25_25_g163_ok, ctcZ_25_25_g164_ok, ctcZ_25_25_g165_ok, ctcZ_25_25_g166_ok, ctcZ_25_25_g167_ok, ctcZ_25_25_g168_ok, ctcZ_25_25_g169_ok, ctcZ_25_25_g170_ok, ctcZ_25_25_g171_ok, ctcZ_25_25_g172_ok, ctcZ_25_25_g173_ok, ctcZ_25_25_g174_ok, ctcZ_25_25_g175_ok, ctcZ_25_25_g176_ok, ctcZ_25_25_g177_ok, ctcZ_25_25_g178_ok, ctcZ_25_25_g179_ok, ctcZ_25_25_g180_ok, ctcZ_25_25_g181_ok, ctcZ_25_25_g182_ok, ctcZ_25_25_g183_ok, ctcZ_25_25_g184_ok, ctcZ_25_25_g185_ok, ctcZ_25_25_g186_ok, ctcZ_25_25_g187_ok, ctcZ_25_25_g188_ok, ctcZ_25_25_g189_ok, ctcZ_25_25_g190_ok, ctcZ_25_25_g191_ok, ctcZ_25_25_g192_ok, Bool.and_self]

def ctcZ_25_25_c07 : List CRun := ctcZ_25_25_g193 ++ ctcZ_25_25_g194 ++ ctcZ_25_25_g195 ++ ctcZ_25_25_g196 ++ ctcZ_25_25_g197 ++ ctcZ_25_25_g198 ++ ctcZ_25_25_g199 ++ ctcZ_25_25_g200 ++ ctcZ_25_25_g201 ++ ctcZ_25_25_g202 ++ ctcZ_25_25_g203 ++ ctcZ_25_25_g204 ++ ctcZ_25_25_g205 ++ ctcZ_25_25_g206 ++ ctcZ_25_25_g207 ++ ctcZ_25_25_g208 ++ ctcZ_25_25_g209 ++ ctcZ_25_25_g210 ++ ctcZ_25_25_g211 ++ ctcZ_25_25_g212 ++ ctcZ_25_25_g213 ++ ctcZ_25_25_g214 ++ ctcZ_25_25_g215 ++ ctcZ_25_25_g216 ++ ctcZ_25_25_g217 ++ ctcZ_25_25_g218 ++ ctcZ_25_25_g219 ++ ctcZ_25_25_g220 ++ ctcZ_25_25_g221 ++ ctcZ_25_25_g222 ++ ctcZ_25_25_g223 ++ ctcZ_25_25_g224

theorem ctcZ_25_25_c07_ok : (ctcZ_25_25_c07).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c07, List.all_append, ctcZ_25_25_g193_ok, ctcZ_25_25_g194_ok, ctcZ_25_25_g195_ok, ctcZ_25_25_g196_ok, ctcZ_25_25_g197_ok, ctcZ_25_25_g198_ok, ctcZ_25_25_g199_ok, ctcZ_25_25_g200_ok, ctcZ_25_25_g201_ok, ctcZ_25_25_g202_ok, ctcZ_25_25_g203_ok, ctcZ_25_25_g204_ok, ctcZ_25_25_g205_ok, ctcZ_25_25_g206_ok, ctcZ_25_25_g207_ok, ctcZ_25_25_g208_ok, ctcZ_25_25_g209_ok, ctcZ_25_25_g210_ok, ctcZ_25_25_g211_ok, ctcZ_25_25_g212_ok, ctcZ_25_25_g213_ok, ctcZ_25_25_g214_ok, ctcZ_25_25_g215_ok, ctcZ_25_25_g216_ok, ctcZ_25_25_g217_ok, ctcZ_25_25_g218_ok, ctcZ_25_25_g219_ok, ctcZ_25_25_g220_ok, ctcZ_25_25_g221_ok, ctcZ_25_25_g222_ok, ctcZ_25_25_g223_ok, ctcZ_25_25_g224_ok, Bool.and_self]

def ctcZ_25_25_c08 : List CRun := ctcZ_25_25_g225 ++ ctcZ_25_25_g226 ++ ctcZ_25_25_g227 ++ ctcZ_25_25_g228 ++ ctcZ_25_25_g229 ++ ctcZ_25_25_g230 ++ ctcZ_25_25_g231 ++ ctcZ_25_25_g232 ++ ctcZ_25_25_g233 ++ ctcZ_25_25_g234 ++ ctcZ_25_25_g235 ++ ctcZ_25_25_g236 ++ ctcZ_25_25_g237 ++ ctcZ_25_25_g238 ++ ctcZ_25_25_g239 ++ ctcZ_25_25_g240 ++ ctcZ_25_25_g241 ++ ctcZ_25_25_g242 ++ ctcZ_25_25_g243 ++ ctcZ_25_25_g244 ++ ctcZ_25_25_g245 ++ ctcZ_25_25_g246 ++ ctcZ_25_25_g247 ++ ctcZ_25_25_g248 ++ ctcZ_25_25_g249 ++ ctcZ_25_25_g250 ++ ctcZ_25_25_g251 ++ ctcZ_25_25_g252 ++ ctcZ_25_25_g253 ++ ctcZ_25_25_g254 ++ ctcZ_25_25_g255 ++ ctcZ_25_25_g256

theorem ctcZ_25_25_c08_ok : (ctcZ_25_25_c08).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c08, List.all_append, ctcZ_25_25_g225_ok, ctcZ_25_25_g226_ok, ctcZ_25_25_g227_ok, ctcZ_25_25_g228_ok, ctcZ_25_25_g229_ok, ctcZ_25_25_g230_ok, ctcZ_25_25_g231_ok, ctcZ_25_25_g232_ok, ctcZ_25_25_g233_ok, ctcZ_25_25_g234_ok, ctcZ_25_25_g235_ok, ctcZ_25_25_g236_ok, ctcZ_25_25_g237_ok, ctcZ_25_25_g238_ok, ctcZ_25_25_g239_ok, ctcZ_25_25_g240_ok, ctcZ_25_25_g241_ok, ctcZ_25_25_g242_ok, ctcZ_25_25_g243_ok, ctcZ_25_25_g244_ok, ctcZ_25_25_g245_ok, ctcZ_25_25_g246_ok, ctcZ_25_25_g247_ok, ctcZ_25_25_g248_ok, ctcZ_25_25_g249_ok, ctcZ_25_25_g250_ok, ctcZ_25_25_g251_ok, ctcZ_25_25_g252_ok, ctcZ_25_25_g253_ok, ctcZ_25_25_g254_ok, ctcZ_25_25_g255_ok, ctcZ_25_25_g256_ok, Bool.and_self]

def ctcZ_25_25_c09 : List CRun := ctcZ_25_25_g257 ++ ctcZ_25_25_g258 ++ ctcZ_25_25_g259 ++ ctcZ_25_25_g260 ++ ctcZ_25_25_g261 ++ ctcZ_25_25_g262 ++ ctcZ_25_25_g263 ++ ctcZ_25_25_g264 ++ ctcZ_25_25_g265 ++ ctcZ_25_25_g266 ++ ctcZ_25_25_g267 ++ ctcZ_25_25_g268 ++ ctcZ_25_25_g269 ++ ctcZ_25_25_g270 ++ ctcZ_25_25_g271 ++ ctcZ_25_25_g272 ++ ctcZ_25_25_g273 ++ ctcZ_25_25_g274 ++ ctcZ_25_25_g275 ++ ctcZ_25_25_g276 ++ ctcZ_25_25_g277 ++ ctcZ_25_25_g278 ++ ctcZ_25_25_g279 ++ ctcZ_25_25_g280 ++ ctcZ_25_25_g281 ++ ctcZ_25_25_g282 ++ ctcZ_25_25_g283 ++ ctcZ_25_25_g284 ++ ctcZ_25_25_g285 ++ ctcZ_25_25_g286 ++ ctcZ_25_25_g287 ++ ctcZ_25_25_g288

theorem ctcZ_25_25_c09_ok : (ctcZ_25_25_c09).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c09, List.all_append, ctcZ_25_25_g257_ok, ctcZ_25_25_g258_ok, ctcZ_25_25_g259_ok, ctcZ_25_25_g260_ok, ctcZ_25_25_g261_ok, ctcZ_25_25_g262_ok, ctcZ_25_25_g263_ok, ctcZ_25_25_g264_ok, ctcZ_25_25_g265_ok, ctcZ_25_25_g266_ok, ctcZ_25_25_g267_ok, ctcZ_25_25_g268_ok, ctcZ_25_25_g269_ok, ctcZ_25_25_g270_ok, ctcZ_25_25_g271_ok, ctcZ_25_25_g272_ok, ctcZ_25_25_g273_ok, ctcZ_25_25_g274_ok, ctcZ_25_25_g275_ok, ctcZ_25_25_g276_ok, ctcZ_25_25_g277_ok, ctcZ_25_25_g278_ok, ctcZ_25_25_g279_ok, ctcZ_25_25_g280_ok, ctcZ_25_25_g281_ok, ctcZ_25_25_g282_ok, ctcZ_25_25_g283_ok, ctcZ_25_25_g284_ok, ctcZ_25_25_g285_ok, ctcZ_25_25_g286_ok, ctcZ_25_25_g287_ok, ctcZ_25_25_g288_ok, Bool.and_self]

def ctcZ_25_25_c10 : List CRun := ctcZ_25_25_g289 ++ ctcZ_25_25_g290 ++ ctcZ_25_25_g291 ++ ctcZ_25_25_g292 ++ ctcZ_25_25_g293 ++ ctcZ_25_25_g294 ++ ctcZ_25_25_g295 ++ ctcZ_25_25_g296 ++ ctcZ_25_25_g297 ++ ctcZ_25_25_g298 ++ ctcZ_25_25_g299 ++ ctcZ_25_25_g300 ++ ctcZ_25_25_g301 ++ ctcZ_25_25_g302 ++ ctcZ_25_25_g303 ++ ctcZ_25_25_g304 ++ ctcZ_25_25_g305 ++ ctcZ_25_25_g306 ++ ctcZ_25_25_g307 ++ ctcZ_25_25_g308 ++ ctcZ_25_25_g309 ++ ctcZ_25_25_g310 ++ ctcZ_25_25_g311 ++ ctcZ_25_25_g312 ++ ctcZ_25_25_g313 ++ ctcZ_25_25_g314 ++ ctcZ_25_25_g315 ++ ctcZ_25_25_g316 ++ ctcZ_25_25_g317 ++ ctcZ_25_25_g318 ++ ctcZ_25_25_g319 ++ ctcZ_25_25_g320

theorem ctcZ_25_25_c10_ok : (ctcZ_25_25_c10).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c10, List.all_append, ctcZ_25_25_g289_ok, ctcZ_25_25_g290_ok, ctcZ_25_25_g291_ok, ctcZ_25_25_g292_ok, ctcZ_25_25_g293_ok, ctcZ_25_25_g294_ok, ctcZ_25_25_g295_ok, ctcZ_25_25_g296_ok, ctcZ_25_25_g297_ok, ctcZ_25_25_g298_ok, ctcZ_25_25_g299_ok, ctcZ_25_25_g300_ok, ctcZ_25_25_g301_ok, ctcZ_25_25_g302_ok, ctcZ_25_25_g303_ok, ctcZ_25_25_g304_ok, ctcZ_25_25_g305_ok, ctcZ_25_25_g306_ok, ctcZ_25_25_g307_ok, ctcZ_25_25_g308_ok, ctcZ_25_25_g309_ok, ctcZ_25_25_g310_ok, ctcZ_25_25_g311_ok, ctcZ_25_25_g312_ok, ctcZ_25_25_g313_ok, ctcZ_25_25_g314_ok, ctcZ_25_25_g315_ok, ctcZ_25_25_g316_ok, ctcZ_25_25_g317_ok, ctcZ_25_25_g318_ok, ctcZ_25_25_g319_ok, ctcZ_25_25_g320_ok, Bool.and_self]

def ctcZ_25_25_c11 : List CRun := ctcZ_25_25_g321 ++ ctcZ_25_25_g322 ++ ctcZ_25_25_g323 ++ ctcZ_25_25_g324 ++ ctcZ_25_25_g325 ++ ctcZ_25_25_g326 ++ ctcZ_25_25_g327 ++ ctcZ_25_25_g328 ++ ctcZ_25_25_g329 ++ ctcZ_25_25_g330 ++ ctcZ_25_25_g331 ++ ctcZ_25_25_g332 ++ ctcZ_25_25_g333 ++ ctcZ_25_25_g334 ++ ctcZ_25_25_g335 ++ ctcZ_25_25_g336 ++ ctcZ_25_25_g337 ++ ctcZ_25_25_g338 ++ ctcZ_25_25_g339 ++ ctcZ_25_25_g340 ++ ctcZ_25_25_g341 ++ ctcZ_25_25_g342 ++ ctcZ_25_25_g343 ++ ctcZ_25_25_g344 ++ ctcZ_25_25_g345 ++ ctcZ_25_25_g346 ++ ctcZ_25_25_g347 ++ ctcZ_25_25_g348 ++ ctcZ_25_25_g349 ++ ctcZ_25_25_g350 ++ ctcZ_25_25_g351 ++ ctcZ_25_25_g352

theorem ctcZ_25_25_c11_ok : (ctcZ_25_25_c11).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c11, List.all_append, ctcZ_25_25_g321_ok, ctcZ_25_25_g322_ok, ctcZ_25_25_g323_ok, ctcZ_25_25_g324_ok, ctcZ_25_25_g325_ok, ctcZ_25_25_g326_ok, ctcZ_25_25_g327_ok, ctcZ_25_25_g328_ok, ctcZ_25_25_g329_ok, ctcZ_25_25_g330_ok, ctcZ_25_25_g331_ok, ctcZ_25_25_g332_ok, ctcZ_25_25_g333_ok, ctcZ_25_25_g334_ok, ctcZ_25_25_g335_ok, ctcZ_25_25_g336_ok, ctcZ_25_25_g337_ok, ctcZ_25_25_g338_ok, ctcZ_25_25_g339_ok, ctcZ_25_25_g340_ok, ctcZ_25_25_g341_ok, ctcZ_25_25_g342_ok, ctcZ_25_25_g343_ok, ctcZ_25_25_g344_ok, ctcZ_25_25_g345_ok, ctcZ_25_25_g346_ok, ctcZ_25_25_g347_ok, ctcZ_25_25_g348_ok, ctcZ_25_25_g349_ok, ctcZ_25_25_g350_ok, ctcZ_25_25_g351_ok, ctcZ_25_25_g352_ok, Bool.and_self]

def ctcZ_25_25_c12 : List CRun := ctcZ_25_25_g353 ++ ctcZ_25_25_g354 ++ ctcZ_25_25_g355 ++ ctcZ_25_25_g356 ++ ctcZ_25_25_g357 ++ ctcZ_25_25_g358 ++ ctcZ_25_25_g359 ++ ctcZ_25_25_g360 ++ ctcZ_25_25_g361 ++ ctcZ_25_25_g362 ++ ctcZ_25_25_g363 ++ ctcZ_25_25_g364 ++ ctcZ_25_25_g365 ++ ctcZ_25_25_g366 ++ ctcZ_25_25_g367 ++ ctcZ_25_25_g368 ++ ctcZ_25_25_g369 ++ ctcZ_25_25_g370 ++ ctcZ_25_25_g371 ++ ctcZ_25_25_g372 ++ ctcZ_25_25_g373 ++ ctcZ_25_25_g374 ++ ctcZ_25_25_g375 ++ ctcZ_25_25_g376 ++ ctcZ_25_25_g377 ++ ctcZ_25_25_g378 ++ ctcZ_25_25_g379 ++ ctcZ_25_25_g380 ++ ctcZ_25_25_g381 ++ ctcZ_25_25_g382

theorem ctcZ_25_25_c12_ok : (ctcZ_25_25_c12).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25_c12, List.all_append, ctcZ_25_25_g353_ok, ctcZ_25_25_g354_ok, ctcZ_25_25_g355_ok, ctcZ_25_25_g356_ok, ctcZ_25_25_g357_ok, ctcZ_25_25_g358_ok, ctcZ_25_25_g359_ok, ctcZ_25_25_g360_ok, ctcZ_25_25_g361_ok, ctcZ_25_25_g362_ok, ctcZ_25_25_g363_ok, ctcZ_25_25_g364_ok, ctcZ_25_25_g365_ok, ctcZ_25_25_g366_ok, ctcZ_25_25_g367_ok, ctcZ_25_25_g368_ok, ctcZ_25_25_g369_ok, ctcZ_25_25_g370_ok, ctcZ_25_25_g371_ok, ctcZ_25_25_g372_ok, ctcZ_25_25_g373_ok, ctcZ_25_25_g374_ok, ctcZ_25_25_g375_ok, ctcZ_25_25_g376_ok, ctcZ_25_25_g377_ok, ctcZ_25_25_g378_ok, ctcZ_25_25_g379_ok, ctcZ_25_25_g380_ok, ctcZ_25_25_g381_ok, ctcZ_25_25_g382_ok, Bool.and_self]

def ctcZ_25_25 : List CRun := ctcZ_25_25_c01 ++ ctcZ_25_25_c02 ++ ctcZ_25_25_c03 ++ ctcZ_25_25_c04 ++ ctcZ_25_25_c05 ++ ctcZ_25_25_c06 ++ ctcZ_25_25_c07 ++ ctcZ_25_25_c08 ++ ctcZ_25_25_c09 ++ ctcZ_25_25_c10 ++ ctcZ_25_25_c11 ++ ctcZ_25_25_c12

theorem ctcZ_25_25_ok : (ctcZ_25_25).all (ctcRunChk 25 25) = true := by
  simp only [ctcZ_25_25, List.all_append, ctcZ_25_25_c01_ok, ctcZ_25_25_c02_ok, ctcZ_25_25_c03_ok, ctcZ_25_25_c04_ok, ctcZ_25_25_c05_ok, ctcZ_25_25_c06_ok, ctcZ_25_25_c07_ok, ctcZ_25_25_c08_ok, ctcZ_25_25_c09_ok, ctcZ_25_25_c10_ok, ctcZ_25_25_c11_ok, ctcZ_25_25_c12_ok, Bool.and_self]

theorem ctcZ_25_25_covD : ctcCoverD 25 25 7 ctcZ_25_25 = true := by decide +kernel

theorem ctcZ_25_25_s01 : ctcSEx 25 25 0 false 0 = true := by decide +kernel

theorem ctcZ_25_25_s02 : ctcSCd 25 25 7 ctcZ_25_25 0 false 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s03 : ctcSCd 25 25 7 ctcZ_25_25 0 false 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s04 : ctcSEx 25 25 0 true 0 = true := by decide +kernel

theorem ctcZ_25_25_s05 : ctcSCd 25 25 7 ctcZ_25_25 0 true 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s06 : ctcSCd 25 25 7 ctcZ_25_25 0 true 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s07 : ctcSEx 25 25 1 false 0 = true := by decide +kernel

theorem ctcZ_25_25_s08 : ctcSCd 25 25 7 ctcZ_25_25 1 false 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s09 : ctcSCd 25 25 7 ctcZ_25_25 1 false 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s10 : ctcSEx 25 25 1 true 0 = true := by decide +kernel

theorem ctcZ_25_25_s11 : ctcSCd 25 25 7 ctcZ_25_25 1 true 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s12 : ctcSCd 25 25 7 ctcZ_25_25 1 true 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s13 : ctcSEx 25 25 2 false 0 = true := by decide +kernel

theorem ctcZ_25_25_s14 : ctcSCd 25 25 7 ctcZ_25_25 2 false 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s15 : ctcSCd 25 25 7 ctcZ_25_25 2 false 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s16 : ctcSEx 25 25 2 true 0 = true := by decide +kernel

theorem ctcZ_25_25_s17 : ctcSCd 25 25 7 ctcZ_25_25 2 true 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s18 : ctcSCd 25 25 7 ctcZ_25_25 2 true 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s19 : ctcSEx 25 25 3 false 0 = true := by decide +kernel

theorem ctcZ_25_25_s20 : ctcSCd 25 25 7 ctcZ_25_25 3 false 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s21 : ctcSCd 25 25 7 ctcZ_25_25 3 false 2 0 = true := by decide +kernel

theorem ctcZ_25_25_s22 : ctcSEx 25 25 3 true 0 = true := by decide +kernel

theorem ctcZ_25_25_s23 : ctcSCd 25 25 7 ctcZ_25_25 3 true 1 0 = true := by decide +kernel

theorem ctcZ_25_25_s24 : ctcSCd 25 25 7 ctcZ_25_25 3 true 2 0 = true := by decide +kernel

theorem ctcZ_25_25_covS : ctcCoverS 25 25 7 ctcZ_25_25 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, true, 0), (0, true, 1), (0, true, 2), (1, false, 0), (1, false, 1), (1, false, 2), (1, true, 0), (1, true, 1), (1, true, 2), (2, false, 0), (2, false, 1), (2, false, 2), (2, true, 0), (2, true, 1), (2, true, 2), (3, false, 0), (3, false, 1), (3, false, 2), (3, true, 0), (3, true, 1), (3, true, 2)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s03)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s04)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s06)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s08)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s09)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s10)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s11)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s12)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s15)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s16)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s17)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s18)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s19)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s20)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s21)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_25_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_25_s24)
    ctc_all_nil))))))))))))))))))))))))

theorem ctcZ_25_25_dat : ctcPairData 25 25 = true := by decide +kernel

/-- **The pair (25,25)** for every face length. -/
theorem ctc_pairZ_25_25 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 25 25 :=
  ctc_pairOK_of_runs H Lmin 25 25 7 ctcZ_25_25 ctcZ_25_25_ok ctcZ_25_25_covD ctcZ_25_25_covS ctcZ_25_25_dat (by decide) (by decide)

#print axioms ctc_pairZ_25_25

end Erdos64.Planar.HK.S3.Tree
