/-
Erdős Problem 64 for cubic planar graphs: the pair (26,26) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_pairgen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_26_26_p01
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p02
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p03
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p04
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p05
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p06
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p07
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p08
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p09
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p10
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p11
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p12
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p13
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p14
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p15
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p16
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p17
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p18
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p19
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p20
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p21
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p22
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p23
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p24
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p25
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p26
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p27
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p28
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p29
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p30
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p31
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p32
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p33
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p34
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p35
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p36
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p37
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p38
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p39
public import Erdos64.Planar.HK.S3.CtcZ_26_26_p40
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_26_26_c01 : List CRun := ctcZ_26_26_g001 ++ ctcZ_26_26_g002 ++ ctcZ_26_26_g003 ++ ctcZ_26_26_g004 ++ ctcZ_26_26_g005 ++ ctcZ_26_26_g006 ++ ctcZ_26_26_g007 ++ ctcZ_26_26_g008 ++ ctcZ_26_26_g009 ++ ctcZ_26_26_g010 ++ ctcZ_26_26_g011 ++ ctcZ_26_26_g012 ++ ctcZ_26_26_g013 ++ ctcZ_26_26_g014 ++ ctcZ_26_26_g015 ++ ctcZ_26_26_g016 ++ ctcZ_26_26_g017 ++ ctcZ_26_26_g018 ++ ctcZ_26_26_g019 ++ ctcZ_26_26_g020 ++ ctcZ_26_26_g021 ++ ctcZ_26_26_g022 ++ ctcZ_26_26_g023 ++ ctcZ_26_26_g024 ++ ctcZ_26_26_g025 ++ ctcZ_26_26_g026 ++ ctcZ_26_26_g027 ++ ctcZ_26_26_g028 ++ ctcZ_26_26_g029 ++ ctcZ_26_26_g030 ++ ctcZ_26_26_g031 ++ ctcZ_26_26_g032

theorem ctcZ_26_26_c01_ok : (ctcZ_26_26_c01).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c01, List.all_append, ctcZ_26_26_g001_ok, ctcZ_26_26_g002_ok, ctcZ_26_26_g003_ok, ctcZ_26_26_g004_ok, ctcZ_26_26_g005_ok, ctcZ_26_26_g006_ok, ctcZ_26_26_g007_ok, ctcZ_26_26_g008_ok, ctcZ_26_26_g009_ok, ctcZ_26_26_g010_ok, ctcZ_26_26_g011_ok, ctcZ_26_26_g012_ok, ctcZ_26_26_g013_ok, ctcZ_26_26_g014_ok, ctcZ_26_26_g015_ok, ctcZ_26_26_g016_ok, ctcZ_26_26_g017_ok, ctcZ_26_26_g018_ok, ctcZ_26_26_g019_ok, ctcZ_26_26_g020_ok, ctcZ_26_26_g021_ok, ctcZ_26_26_g022_ok, ctcZ_26_26_g023_ok, ctcZ_26_26_g024_ok, ctcZ_26_26_g025_ok, ctcZ_26_26_g026_ok, ctcZ_26_26_g027_ok, ctcZ_26_26_g028_ok, ctcZ_26_26_g029_ok, ctcZ_26_26_g030_ok, ctcZ_26_26_g031_ok, ctcZ_26_26_g032_ok, Bool.and_self]

def ctcZ_26_26_c02 : List CRun := ctcZ_26_26_g033 ++ ctcZ_26_26_g034 ++ ctcZ_26_26_g035 ++ ctcZ_26_26_g036 ++ ctcZ_26_26_g037 ++ ctcZ_26_26_g038 ++ ctcZ_26_26_g039 ++ ctcZ_26_26_g040 ++ ctcZ_26_26_g041 ++ ctcZ_26_26_g042 ++ ctcZ_26_26_g043 ++ ctcZ_26_26_g044 ++ ctcZ_26_26_g045 ++ ctcZ_26_26_g046 ++ ctcZ_26_26_g047 ++ ctcZ_26_26_g048 ++ ctcZ_26_26_g049 ++ ctcZ_26_26_g050 ++ ctcZ_26_26_g051 ++ ctcZ_26_26_g052 ++ ctcZ_26_26_g053 ++ ctcZ_26_26_g054 ++ ctcZ_26_26_g055 ++ ctcZ_26_26_g056 ++ ctcZ_26_26_g057 ++ ctcZ_26_26_g058 ++ ctcZ_26_26_g059 ++ ctcZ_26_26_g060 ++ ctcZ_26_26_g061 ++ ctcZ_26_26_g062 ++ ctcZ_26_26_g063 ++ ctcZ_26_26_g064

theorem ctcZ_26_26_c02_ok : (ctcZ_26_26_c02).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c02, List.all_append, ctcZ_26_26_g033_ok, ctcZ_26_26_g034_ok, ctcZ_26_26_g035_ok, ctcZ_26_26_g036_ok, ctcZ_26_26_g037_ok, ctcZ_26_26_g038_ok, ctcZ_26_26_g039_ok, ctcZ_26_26_g040_ok, ctcZ_26_26_g041_ok, ctcZ_26_26_g042_ok, ctcZ_26_26_g043_ok, ctcZ_26_26_g044_ok, ctcZ_26_26_g045_ok, ctcZ_26_26_g046_ok, ctcZ_26_26_g047_ok, ctcZ_26_26_g048_ok, ctcZ_26_26_g049_ok, ctcZ_26_26_g050_ok, ctcZ_26_26_g051_ok, ctcZ_26_26_g052_ok, ctcZ_26_26_g053_ok, ctcZ_26_26_g054_ok, ctcZ_26_26_g055_ok, ctcZ_26_26_g056_ok, ctcZ_26_26_g057_ok, ctcZ_26_26_g058_ok, ctcZ_26_26_g059_ok, ctcZ_26_26_g060_ok, ctcZ_26_26_g061_ok, ctcZ_26_26_g062_ok, ctcZ_26_26_g063_ok, ctcZ_26_26_g064_ok, Bool.and_self]

def ctcZ_26_26_c03 : List CRun := ctcZ_26_26_g065 ++ ctcZ_26_26_g066 ++ ctcZ_26_26_g067 ++ ctcZ_26_26_g068 ++ ctcZ_26_26_g069 ++ ctcZ_26_26_g070 ++ ctcZ_26_26_g071 ++ ctcZ_26_26_g072 ++ ctcZ_26_26_g073 ++ ctcZ_26_26_g074 ++ ctcZ_26_26_g075 ++ ctcZ_26_26_g076 ++ ctcZ_26_26_g077 ++ ctcZ_26_26_g078 ++ ctcZ_26_26_g079 ++ ctcZ_26_26_g080 ++ ctcZ_26_26_g081 ++ ctcZ_26_26_g082 ++ ctcZ_26_26_g083 ++ ctcZ_26_26_g084 ++ ctcZ_26_26_g085 ++ ctcZ_26_26_g086 ++ ctcZ_26_26_g087 ++ ctcZ_26_26_g088 ++ ctcZ_26_26_g089 ++ ctcZ_26_26_g090 ++ ctcZ_26_26_g091 ++ ctcZ_26_26_g092 ++ ctcZ_26_26_g093 ++ ctcZ_26_26_g094 ++ ctcZ_26_26_g095 ++ ctcZ_26_26_g096

theorem ctcZ_26_26_c03_ok : (ctcZ_26_26_c03).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c03, List.all_append, ctcZ_26_26_g065_ok, ctcZ_26_26_g066_ok, ctcZ_26_26_g067_ok, ctcZ_26_26_g068_ok, ctcZ_26_26_g069_ok, ctcZ_26_26_g070_ok, ctcZ_26_26_g071_ok, ctcZ_26_26_g072_ok, ctcZ_26_26_g073_ok, ctcZ_26_26_g074_ok, ctcZ_26_26_g075_ok, ctcZ_26_26_g076_ok, ctcZ_26_26_g077_ok, ctcZ_26_26_g078_ok, ctcZ_26_26_g079_ok, ctcZ_26_26_g080_ok, ctcZ_26_26_g081_ok, ctcZ_26_26_g082_ok, ctcZ_26_26_g083_ok, ctcZ_26_26_g084_ok, ctcZ_26_26_g085_ok, ctcZ_26_26_g086_ok, ctcZ_26_26_g087_ok, ctcZ_26_26_g088_ok, ctcZ_26_26_g089_ok, ctcZ_26_26_g090_ok, ctcZ_26_26_g091_ok, ctcZ_26_26_g092_ok, ctcZ_26_26_g093_ok, ctcZ_26_26_g094_ok, ctcZ_26_26_g095_ok, ctcZ_26_26_g096_ok, Bool.and_self]

def ctcZ_26_26_c04 : List CRun := ctcZ_26_26_g097 ++ ctcZ_26_26_g098 ++ ctcZ_26_26_g099 ++ ctcZ_26_26_g100 ++ ctcZ_26_26_g101 ++ ctcZ_26_26_g102 ++ ctcZ_26_26_g103 ++ ctcZ_26_26_g104 ++ ctcZ_26_26_g105 ++ ctcZ_26_26_g106 ++ ctcZ_26_26_g107 ++ ctcZ_26_26_g108 ++ ctcZ_26_26_g109 ++ ctcZ_26_26_g110 ++ ctcZ_26_26_g111 ++ ctcZ_26_26_g112 ++ ctcZ_26_26_g113 ++ ctcZ_26_26_g114 ++ ctcZ_26_26_g115 ++ ctcZ_26_26_g116 ++ ctcZ_26_26_g117 ++ ctcZ_26_26_g118 ++ ctcZ_26_26_g119 ++ ctcZ_26_26_g120 ++ ctcZ_26_26_g121 ++ ctcZ_26_26_g122 ++ ctcZ_26_26_g123 ++ ctcZ_26_26_g124 ++ ctcZ_26_26_g125 ++ ctcZ_26_26_g126 ++ ctcZ_26_26_g127 ++ ctcZ_26_26_g128

theorem ctcZ_26_26_c04_ok : (ctcZ_26_26_c04).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c04, List.all_append, ctcZ_26_26_g097_ok, ctcZ_26_26_g098_ok, ctcZ_26_26_g099_ok, ctcZ_26_26_g100_ok, ctcZ_26_26_g101_ok, ctcZ_26_26_g102_ok, ctcZ_26_26_g103_ok, ctcZ_26_26_g104_ok, ctcZ_26_26_g105_ok, ctcZ_26_26_g106_ok, ctcZ_26_26_g107_ok, ctcZ_26_26_g108_ok, ctcZ_26_26_g109_ok, ctcZ_26_26_g110_ok, ctcZ_26_26_g111_ok, ctcZ_26_26_g112_ok, ctcZ_26_26_g113_ok, ctcZ_26_26_g114_ok, ctcZ_26_26_g115_ok, ctcZ_26_26_g116_ok, ctcZ_26_26_g117_ok, ctcZ_26_26_g118_ok, ctcZ_26_26_g119_ok, ctcZ_26_26_g120_ok, ctcZ_26_26_g121_ok, ctcZ_26_26_g122_ok, ctcZ_26_26_g123_ok, ctcZ_26_26_g124_ok, ctcZ_26_26_g125_ok, ctcZ_26_26_g126_ok, ctcZ_26_26_g127_ok, ctcZ_26_26_g128_ok, Bool.and_self]

def ctcZ_26_26_c05 : List CRun := ctcZ_26_26_g129 ++ ctcZ_26_26_g130 ++ ctcZ_26_26_g131 ++ ctcZ_26_26_g132 ++ ctcZ_26_26_g133 ++ ctcZ_26_26_g134 ++ ctcZ_26_26_g135 ++ ctcZ_26_26_g136 ++ ctcZ_26_26_g137 ++ ctcZ_26_26_g138 ++ ctcZ_26_26_g139 ++ ctcZ_26_26_g140 ++ ctcZ_26_26_g141 ++ ctcZ_26_26_g142 ++ ctcZ_26_26_g143 ++ ctcZ_26_26_g144 ++ ctcZ_26_26_g145 ++ ctcZ_26_26_g146 ++ ctcZ_26_26_g147 ++ ctcZ_26_26_g148 ++ ctcZ_26_26_g149 ++ ctcZ_26_26_g150 ++ ctcZ_26_26_g151 ++ ctcZ_26_26_g152 ++ ctcZ_26_26_g153 ++ ctcZ_26_26_g154 ++ ctcZ_26_26_g155 ++ ctcZ_26_26_g156 ++ ctcZ_26_26_g157 ++ ctcZ_26_26_g158 ++ ctcZ_26_26_g159 ++ ctcZ_26_26_g160

theorem ctcZ_26_26_c05_ok : (ctcZ_26_26_c05).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c05, List.all_append, ctcZ_26_26_g129_ok, ctcZ_26_26_g130_ok, ctcZ_26_26_g131_ok, ctcZ_26_26_g132_ok, ctcZ_26_26_g133_ok, ctcZ_26_26_g134_ok, ctcZ_26_26_g135_ok, ctcZ_26_26_g136_ok, ctcZ_26_26_g137_ok, ctcZ_26_26_g138_ok, ctcZ_26_26_g139_ok, ctcZ_26_26_g140_ok, ctcZ_26_26_g141_ok, ctcZ_26_26_g142_ok, ctcZ_26_26_g143_ok, ctcZ_26_26_g144_ok, ctcZ_26_26_g145_ok, ctcZ_26_26_g146_ok, ctcZ_26_26_g147_ok, ctcZ_26_26_g148_ok, ctcZ_26_26_g149_ok, ctcZ_26_26_g150_ok, ctcZ_26_26_g151_ok, ctcZ_26_26_g152_ok, ctcZ_26_26_g153_ok, ctcZ_26_26_g154_ok, ctcZ_26_26_g155_ok, ctcZ_26_26_g156_ok, ctcZ_26_26_g157_ok, ctcZ_26_26_g158_ok, ctcZ_26_26_g159_ok, ctcZ_26_26_g160_ok, Bool.and_self]

def ctcZ_26_26_c06 : List CRun := ctcZ_26_26_g161 ++ ctcZ_26_26_g162 ++ ctcZ_26_26_g163 ++ ctcZ_26_26_g164 ++ ctcZ_26_26_g165 ++ ctcZ_26_26_g166 ++ ctcZ_26_26_g167 ++ ctcZ_26_26_g168 ++ ctcZ_26_26_g169 ++ ctcZ_26_26_g170 ++ ctcZ_26_26_g171 ++ ctcZ_26_26_g172 ++ ctcZ_26_26_g173 ++ ctcZ_26_26_g174 ++ ctcZ_26_26_g175 ++ ctcZ_26_26_g176 ++ ctcZ_26_26_g177 ++ ctcZ_26_26_g178 ++ ctcZ_26_26_g179 ++ ctcZ_26_26_g180 ++ ctcZ_26_26_g181 ++ ctcZ_26_26_g182 ++ ctcZ_26_26_g183 ++ ctcZ_26_26_g184 ++ ctcZ_26_26_g185 ++ ctcZ_26_26_g186 ++ ctcZ_26_26_g187 ++ ctcZ_26_26_g188 ++ ctcZ_26_26_g189 ++ ctcZ_26_26_g190 ++ ctcZ_26_26_g191 ++ ctcZ_26_26_g192

theorem ctcZ_26_26_c06_ok : (ctcZ_26_26_c06).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c06, List.all_append, ctcZ_26_26_g161_ok, ctcZ_26_26_g162_ok, ctcZ_26_26_g163_ok, ctcZ_26_26_g164_ok, ctcZ_26_26_g165_ok, ctcZ_26_26_g166_ok, ctcZ_26_26_g167_ok, ctcZ_26_26_g168_ok, ctcZ_26_26_g169_ok, ctcZ_26_26_g170_ok, ctcZ_26_26_g171_ok, ctcZ_26_26_g172_ok, ctcZ_26_26_g173_ok, ctcZ_26_26_g174_ok, ctcZ_26_26_g175_ok, ctcZ_26_26_g176_ok, ctcZ_26_26_g177_ok, ctcZ_26_26_g178_ok, ctcZ_26_26_g179_ok, ctcZ_26_26_g180_ok, ctcZ_26_26_g181_ok, ctcZ_26_26_g182_ok, ctcZ_26_26_g183_ok, ctcZ_26_26_g184_ok, ctcZ_26_26_g185_ok, ctcZ_26_26_g186_ok, ctcZ_26_26_g187_ok, ctcZ_26_26_g188_ok, ctcZ_26_26_g189_ok, ctcZ_26_26_g190_ok, ctcZ_26_26_g191_ok, ctcZ_26_26_g192_ok, Bool.and_self]

def ctcZ_26_26_c07 : List CRun := ctcZ_26_26_g193 ++ ctcZ_26_26_g194 ++ ctcZ_26_26_g195 ++ ctcZ_26_26_g196 ++ ctcZ_26_26_g197 ++ ctcZ_26_26_g198 ++ ctcZ_26_26_g199 ++ ctcZ_26_26_g200 ++ ctcZ_26_26_g201 ++ ctcZ_26_26_g202 ++ ctcZ_26_26_g203 ++ ctcZ_26_26_g204 ++ ctcZ_26_26_g205 ++ ctcZ_26_26_g206 ++ ctcZ_26_26_g207 ++ ctcZ_26_26_g208 ++ ctcZ_26_26_g209 ++ ctcZ_26_26_g210 ++ ctcZ_26_26_g211 ++ ctcZ_26_26_g212 ++ ctcZ_26_26_g213 ++ ctcZ_26_26_g214 ++ ctcZ_26_26_g215 ++ ctcZ_26_26_g216 ++ ctcZ_26_26_g217 ++ ctcZ_26_26_g218 ++ ctcZ_26_26_g219 ++ ctcZ_26_26_g220 ++ ctcZ_26_26_g221 ++ ctcZ_26_26_g222 ++ ctcZ_26_26_g223 ++ ctcZ_26_26_g224

theorem ctcZ_26_26_c07_ok : (ctcZ_26_26_c07).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c07, List.all_append, ctcZ_26_26_g193_ok, ctcZ_26_26_g194_ok, ctcZ_26_26_g195_ok, ctcZ_26_26_g196_ok, ctcZ_26_26_g197_ok, ctcZ_26_26_g198_ok, ctcZ_26_26_g199_ok, ctcZ_26_26_g200_ok, ctcZ_26_26_g201_ok, ctcZ_26_26_g202_ok, ctcZ_26_26_g203_ok, ctcZ_26_26_g204_ok, ctcZ_26_26_g205_ok, ctcZ_26_26_g206_ok, ctcZ_26_26_g207_ok, ctcZ_26_26_g208_ok, ctcZ_26_26_g209_ok, ctcZ_26_26_g210_ok, ctcZ_26_26_g211_ok, ctcZ_26_26_g212_ok, ctcZ_26_26_g213_ok, ctcZ_26_26_g214_ok, ctcZ_26_26_g215_ok, ctcZ_26_26_g216_ok, ctcZ_26_26_g217_ok, ctcZ_26_26_g218_ok, ctcZ_26_26_g219_ok, ctcZ_26_26_g220_ok, ctcZ_26_26_g221_ok, ctcZ_26_26_g222_ok, ctcZ_26_26_g223_ok, ctcZ_26_26_g224_ok, Bool.and_self]

def ctcZ_26_26_c08 : List CRun := ctcZ_26_26_g225 ++ ctcZ_26_26_g226 ++ ctcZ_26_26_g227 ++ ctcZ_26_26_g228 ++ ctcZ_26_26_g229 ++ ctcZ_26_26_g230 ++ ctcZ_26_26_g231 ++ ctcZ_26_26_g232 ++ ctcZ_26_26_g233 ++ ctcZ_26_26_g234 ++ ctcZ_26_26_g235 ++ ctcZ_26_26_g236 ++ ctcZ_26_26_g237 ++ ctcZ_26_26_g238 ++ ctcZ_26_26_g239 ++ ctcZ_26_26_g240 ++ ctcZ_26_26_g241 ++ ctcZ_26_26_g242 ++ ctcZ_26_26_g243 ++ ctcZ_26_26_g244 ++ ctcZ_26_26_g245 ++ ctcZ_26_26_g246 ++ ctcZ_26_26_g247 ++ ctcZ_26_26_g248 ++ ctcZ_26_26_g249 ++ ctcZ_26_26_g250 ++ ctcZ_26_26_g251 ++ ctcZ_26_26_g252 ++ ctcZ_26_26_g253 ++ ctcZ_26_26_g254 ++ ctcZ_26_26_g255 ++ ctcZ_26_26_g256

theorem ctcZ_26_26_c08_ok : (ctcZ_26_26_c08).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c08, List.all_append, ctcZ_26_26_g225_ok, ctcZ_26_26_g226_ok, ctcZ_26_26_g227_ok, ctcZ_26_26_g228_ok, ctcZ_26_26_g229_ok, ctcZ_26_26_g230_ok, ctcZ_26_26_g231_ok, ctcZ_26_26_g232_ok, ctcZ_26_26_g233_ok, ctcZ_26_26_g234_ok, ctcZ_26_26_g235_ok, ctcZ_26_26_g236_ok, ctcZ_26_26_g237_ok, ctcZ_26_26_g238_ok, ctcZ_26_26_g239_ok, ctcZ_26_26_g240_ok, ctcZ_26_26_g241_ok, ctcZ_26_26_g242_ok, ctcZ_26_26_g243_ok, ctcZ_26_26_g244_ok, ctcZ_26_26_g245_ok, ctcZ_26_26_g246_ok, ctcZ_26_26_g247_ok, ctcZ_26_26_g248_ok, ctcZ_26_26_g249_ok, ctcZ_26_26_g250_ok, ctcZ_26_26_g251_ok, ctcZ_26_26_g252_ok, ctcZ_26_26_g253_ok, ctcZ_26_26_g254_ok, ctcZ_26_26_g255_ok, ctcZ_26_26_g256_ok, Bool.and_self]

def ctcZ_26_26_c09 : List CRun := ctcZ_26_26_g257 ++ ctcZ_26_26_g258 ++ ctcZ_26_26_g259 ++ ctcZ_26_26_g260 ++ ctcZ_26_26_g261 ++ ctcZ_26_26_g262 ++ ctcZ_26_26_g263 ++ ctcZ_26_26_g264 ++ ctcZ_26_26_g265 ++ ctcZ_26_26_g266 ++ ctcZ_26_26_g267 ++ ctcZ_26_26_g268 ++ ctcZ_26_26_g269 ++ ctcZ_26_26_g270 ++ ctcZ_26_26_g271 ++ ctcZ_26_26_g272 ++ ctcZ_26_26_g273 ++ ctcZ_26_26_g274 ++ ctcZ_26_26_g275 ++ ctcZ_26_26_g276 ++ ctcZ_26_26_g277 ++ ctcZ_26_26_g278 ++ ctcZ_26_26_g279 ++ ctcZ_26_26_g280 ++ ctcZ_26_26_g281 ++ ctcZ_26_26_g282 ++ ctcZ_26_26_g283 ++ ctcZ_26_26_g284 ++ ctcZ_26_26_g285 ++ ctcZ_26_26_g286 ++ ctcZ_26_26_g287 ++ ctcZ_26_26_g288

theorem ctcZ_26_26_c09_ok : (ctcZ_26_26_c09).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c09, List.all_append, ctcZ_26_26_g257_ok, ctcZ_26_26_g258_ok, ctcZ_26_26_g259_ok, ctcZ_26_26_g260_ok, ctcZ_26_26_g261_ok, ctcZ_26_26_g262_ok, ctcZ_26_26_g263_ok, ctcZ_26_26_g264_ok, ctcZ_26_26_g265_ok, ctcZ_26_26_g266_ok, ctcZ_26_26_g267_ok, ctcZ_26_26_g268_ok, ctcZ_26_26_g269_ok, ctcZ_26_26_g270_ok, ctcZ_26_26_g271_ok, ctcZ_26_26_g272_ok, ctcZ_26_26_g273_ok, ctcZ_26_26_g274_ok, ctcZ_26_26_g275_ok, ctcZ_26_26_g276_ok, ctcZ_26_26_g277_ok, ctcZ_26_26_g278_ok, ctcZ_26_26_g279_ok, ctcZ_26_26_g280_ok, ctcZ_26_26_g281_ok, ctcZ_26_26_g282_ok, ctcZ_26_26_g283_ok, ctcZ_26_26_g284_ok, ctcZ_26_26_g285_ok, ctcZ_26_26_g286_ok, ctcZ_26_26_g287_ok, ctcZ_26_26_g288_ok, Bool.and_self]

def ctcZ_26_26_c10 : List CRun := ctcZ_26_26_g289 ++ ctcZ_26_26_g290 ++ ctcZ_26_26_g291 ++ ctcZ_26_26_g292 ++ ctcZ_26_26_g293 ++ ctcZ_26_26_g294 ++ ctcZ_26_26_g295 ++ ctcZ_26_26_g296 ++ ctcZ_26_26_g297 ++ ctcZ_26_26_g298

theorem ctcZ_26_26_c10_ok : (ctcZ_26_26_c10).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26_c10, List.all_append, ctcZ_26_26_g289_ok, ctcZ_26_26_g290_ok, ctcZ_26_26_g291_ok, ctcZ_26_26_g292_ok, ctcZ_26_26_g293_ok, ctcZ_26_26_g294_ok, ctcZ_26_26_g295_ok, ctcZ_26_26_g296_ok, ctcZ_26_26_g297_ok, ctcZ_26_26_g298_ok, Bool.and_self]

def ctcZ_26_26 : List CRun := ctcZ_26_26_c01 ++ ctcZ_26_26_c02 ++ ctcZ_26_26_c03 ++ ctcZ_26_26_c04 ++ ctcZ_26_26_c05 ++ ctcZ_26_26_c06 ++ ctcZ_26_26_c07 ++ ctcZ_26_26_c08 ++ ctcZ_26_26_c09 ++ ctcZ_26_26_c10

theorem ctcZ_26_26_ok : (ctcZ_26_26).all (ctcRunChk 26 26) = true := by
  simp only [ctcZ_26_26, List.all_append, ctcZ_26_26_c01_ok, ctcZ_26_26_c02_ok, ctcZ_26_26_c03_ok, ctcZ_26_26_c04_ok, ctcZ_26_26_c05_ok, ctcZ_26_26_c06_ok, ctcZ_26_26_c07_ok, ctcZ_26_26_c08_ok, ctcZ_26_26_c09_ok, ctcZ_26_26_c10_ok, Bool.and_self]

theorem ctcZ_26_26_covD : ctcCoverD 26 26 9 ctcZ_26_26 = true := by decide +kernel

theorem ctcZ_26_26_s01 : ctcSEx 26 26 0 false 0 = true := by decide +kernel

theorem ctcZ_26_26_s02 : ctcSCd 26 26 9 ctcZ_26_26 0 false 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s03 : ctcSCd 26 26 9 ctcZ_26_26 0 false 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s04 : ctcSCd 26 26 9 ctcZ_26_26 0 false 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s05 : ctcSEx 26 26 0 true 0 = true := by decide +kernel

theorem ctcZ_26_26_s06 : ctcSCd 26 26 9 ctcZ_26_26 0 true 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s07 : ctcSCd 26 26 9 ctcZ_26_26 0 true 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s08 : ctcSCd 26 26 9 ctcZ_26_26 0 true 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s09 : ctcSEx 26 26 1 false 0 = true := by decide +kernel

theorem ctcZ_26_26_s10 : ctcSCd 26 26 9 ctcZ_26_26 1 false 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s11 : ctcSCd 26 26 9 ctcZ_26_26 1 false 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s12 : ctcSCd 26 26 9 ctcZ_26_26 1 false 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s13 : ctcSEx 26 26 1 true 0 = true := by decide +kernel

theorem ctcZ_26_26_s14 : ctcSCd 26 26 9 ctcZ_26_26 1 true 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s15 : ctcSCd 26 26 9 ctcZ_26_26 1 true 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s16 : ctcSCd 26 26 9 ctcZ_26_26 1 true 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s17 : ctcSEx 26 26 2 false 0 = true := by decide +kernel

theorem ctcZ_26_26_s18 : ctcSCd 26 26 9 ctcZ_26_26 2 false 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s19 : ctcSCd 26 26 9 ctcZ_26_26 2 false 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s20 : ctcSCd 26 26 9 ctcZ_26_26 2 false 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s21 : ctcSEx 26 26 2 true 0 = true := by decide +kernel

theorem ctcZ_26_26_s22 : ctcSCd 26 26 9 ctcZ_26_26 2 true 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s23 : ctcSCd 26 26 9 ctcZ_26_26 2 true 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s24 : ctcSCd 26 26 9 ctcZ_26_26 2 true 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s25 : ctcSEx 26 26 3 false 0 = true := by decide +kernel

theorem ctcZ_26_26_s26 : ctcSCd 26 26 9 ctcZ_26_26 3 false 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s27 : ctcSCd 26 26 9 ctcZ_26_26 3 false 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s28 : ctcSCd 26 26 9 ctcZ_26_26 3 false 3 0 = true := by decide +kernel

theorem ctcZ_26_26_s29 : ctcSEx 26 26 3 true 0 = true := by decide +kernel

theorem ctcZ_26_26_s30 : ctcSCd 26 26 9 ctcZ_26_26 3 true 1 0 = true := by decide +kernel

theorem ctcZ_26_26_s31 : ctcSCd 26 26 9 ctcZ_26_26 3 true 2 0 = true := by decide +kernel

theorem ctcZ_26_26_s32 : ctcSCd 26 26 9 ctcZ_26_26 3 true 3 0 = true := by decide +kernel

theorem ctcZ_26_26_covS : ctcCoverS 26 26 9 ctcZ_26_26 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, false, 3), (0, true, 0), (0, true, 1), (0, true, 2), (0, true, 3), (1, false, 0), (1, false, 1), (1, false, 2), (1, false, 3), (1, true, 0), (1, true, 1), (1, true, 2), (1, true, 3), (2, false, 0), (2, false, 1), (2, false, 2), (2, false, 3), (2, true, 0), (2, true, 1), (2, true, 2), (2, true, 3), (3, false, 0), (3, false, 1), (3, false, 2), (3, false, 3), (3, true, 0), (3, true, 1), (3, true, 2), (3, true, 3)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s03)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s04)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s06)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s08)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s09)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s10)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s11)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s12)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s15)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s16)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s17)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s18)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s19)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s20)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s21)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s24)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s25)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s26)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s27)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s28)
    (ctc_all_cons (ctcSC_of_ex ctcZ_26_26_s29)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s30)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s31)
    (ctc_all_cons (ctcSC_of_d ctcZ_26_26_s32)
    ctc_all_nil))))))))))))))))))))))))))))))))

theorem ctcZ_26_26_dat : ctcPairData 26 26 = true := by decide +kernel

/-- **The pair (26,26)** for every face length. -/
theorem ctc_pairZ_26_26 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 26 26 :=
  ctc_pairOK_of_runs H Lmin 26 26 9 ctcZ_26_26 ctcZ_26_26_ok ctcZ_26_26_covD ctcZ_26_26_covS ctcZ_26_26_dat (by decide) (by decide)

#print axioms ctc_pairZ_26_26

end Erdos64.Planar.HK.S3.Tree
