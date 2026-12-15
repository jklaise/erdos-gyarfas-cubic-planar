/-
Erdős Problem 64 for cubic planar graphs: the pair (25,27) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_splitgen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_25_27_p01
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p02
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p03
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p04
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p05
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p06
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p07
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p08
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p09
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p10
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p11
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p12
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p13
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p14
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p15
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p16
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p17
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p18
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p19
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p20
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p21
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p22
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p23
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p24
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p25
public import Erdos64.Planar.HK.S3.CtcZ_25_27_p26
public import Erdos64.Planar.HK.S3.CtcZ_25_27_x01
public import Erdos64.Planar.HK.S3.CtcZ_25_27_x02
public import Erdos64.Planar.HK.S3.CtcZ_25_27_x03
public import Erdos64.Planar.HK.S3.CtcZ_25_27_x04
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_25_27_c01 : List CRun := [ctcZ_25_27_r001, ctcZ_25_27_r002, ctcZ_25_27_r003, ctcZ_25_27_r004, ctcZ_25_27_r005, ctcZ_25_27_r006, ctcZ_25_27_r007, ctcZ_25_27_r008, ctcZ_25_27_r009, ctcZ_25_27_r010, ctcZ_25_27_r011, ctcZ_25_27_r012, ctcZ_25_27_r013, ctcZ_25_27_r014, ctcZ_25_27_r015, ctcZ_25_27_r016, ctcZ_25_27_r017, ctcZ_25_27_r018, ctcZ_25_27_r019, ctcZ_25_27_r020, ctcZ_25_27_r021, ctcZ_25_27_r022, ctcZ_25_27_r023, ctcZ_25_27_r024, ctcZ_25_27_r025, ctcZ_25_27_r026, ctcZ_25_27_r027, ctcZ_25_27_r028, ctcZ_25_27_r029, ctcZ_25_27_r030, ctcZ_25_27_r031, ctcZ_25_27_r032]

theorem ctcZ_25_27_c01_ok : (ctcZ_25_27_c01).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c01, List.all_cons, List.all_nil, ctcZ_25_27_r001_ok, ctcZ_25_27_r002_ok, ctcZ_25_27_r003_ok, ctcZ_25_27_r004_ok, ctcZ_25_27_r005_ok, ctcZ_25_27_r006_ok, ctcZ_25_27_r007_ok, ctcZ_25_27_r008_ok, ctcZ_25_27_r009_ok, ctcZ_25_27_r010_ok, ctcZ_25_27_r011_ok, ctcZ_25_27_r012_ok, ctcZ_25_27_r013_ok, ctcZ_25_27_r014_ok, ctcZ_25_27_r015_ok, ctcZ_25_27_r016_ok, ctcZ_25_27_r017_ok, ctcZ_25_27_r018_ok, ctcZ_25_27_r019_ok, ctcZ_25_27_r020_ok, ctcZ_25_27_r021_ok, ctcZ_25_27_r022_ok, ctcZ_25_27_r023_ok, ctcZ_25_27_r024_ok, ctcZ_25_27_r025_ok, ctcZ_25_27_r026_ok, ctcZ_25_27_r027_ok, ctcZ_25_27_r028_ok, ctcZ_25_27_r029_ok, ctcZ_25_27_r030_ok, ctcZ_25_27_r031_ok, ctcZ_25_27_r032_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_27_c02 : List CRun := [ctcZ_25_27_r033, ctcZ_25_27_r034, ctcZ_25_27_r035, ctcZ_25_27_r036, ctcZ_25_27_r037, ctcZ_25_27_r038, ctcZ_25_27_r039, ctcZ_25_27_r040, ctcZ_25_27_r041, ctcZ_25_27_r042, ctcZ_25_27_r043, ctcZ_25_27_r044, ctcZ_25_27_r045, ctcZ_25_27_r046, ctcZ_25_27_r047, ctcZ_25_27_r048, ctcZ_25_27_r049, ctcZ_25_27_r050, ctcZ_25_27_r051, ctcZ_25_27_r052, ctcZ_25_27_r053, ctcZ_25_27_r054, ctcZ_25_27_r055, ctcZ_25_27_r056, ctcZ_25_27_r057, ctcZ_25_27_r058, ctcZ_25_27_r059, ctcZ_25_27_r060, ctcZ_25_27_r061, ctcZ_25_27_r062, ctcZ_25_27_r063, ctcZ_25_27_r064]

theorem ctcZ_25_27_c02_ok : (ctcZ_25_27_c02).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c02, List.all_cons, List.all_nil, ctcZ_25_27_r033_ok, ctcZ_25_27_r034_ok, ctcZ_25_27_r035_ok, ctcZ_25_27_r036_ok, ctcZ_25_27_r037_ok, ctcZ_25_27_r038_ok, ctcZ_25_27_r039_ok, ctcZ_25_27_r040_ok, ctcZ_25_27_r041_ok, ctcZ_25_27_r042_ok, ctcZ_25_27_r043_ok, ctcZ_25_27_r044_ok, ctcZ_25_27_r045_ok, ctcZ_25_27_r046_ok, ctcZ_25_27_r047_ok, ctcZ_25_27_r048_ok, ctcZ_25_27_r049_ok, ctcZ_25_27_r050_ok, ctcZ_25_27_r051_ok, ctcZ_25_27_r052_ok, ctcZ_25_27_r053_ok, ctcZ_25_27_r054_ok, ctcZ_25_27_r055_ok, ctcZ_25_27_r056_ok, ctcZ_25_27_r057_ok, ctcZ_25_27_r058_ok, ctcZ_25_27_r059_ok, ctcZ_25_27_r060_ok, ctcZ_25_27_r061_ok, ctcZ_25_27_r062_ok, ctcZ_25_27_r063_ok, ctcZ_25_27_r064_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_27_c03 : List CRun := [ctcZ_25_27_r065, ctcZ_25_27_r066, ctcZ_25_27_r067, ctcZ_25_27_r068, ctcZ_25_27_r069, ctcZ_25_27_r070, ctcZ_25_27_r071, ctcZ_25_27_r072, ctcZ_25_27_r073, ctcZ_25_27_r074, ctcZ_25_27_r075, ctcZ_25_27_r076, ctcZ_25_27_r077, ctcZ_25_27_r078, ctcZ_25_27_r079, ctcZ_25_27_r080]

theorem ctcZ_25_27_c03_ok : (ctcZ_25_27_c03).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c03, List.all_cons, List.all_nil, ctcZ_25_27_r065_ok, ctcZ_25_27_r066_ok, ctcZ_25_27_r067_ok, ctcZ_25_27_r068_ok, ctcZ_25_27_r069_ok, ctcZ_25_27_r070_ok, ctcZ_25_27_r071_ok, ctcZ_25_27_r072_ok, ctcZ_25_27_r073_ok, ctcZ_25_27_r074_ok, ctcZ_25_27_r075_ok, ctcZ_25_27_r076_ok, ctcZ_25_27_r077_ok, ctcZ_25_27_r078_ok, ctcZ_25_27_r079_ok, ctcZ_25_27_r080_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_27_c04 : List CRun := ctcZ_25_27_g001 ++ ctcZ_25_27_g002 ++ ctcZ_25_27_g003 ++ ctcZ_25_27_g004 ++ ctcZ_25_27_g005 ++ ctcZ_25_27_g006 ++ ctcZ_25_27_g007 ++ ctcZ_25_27_g008 ++ ctcZ_25_27_g009 ++ ctcZ_25_27_g010 ++ ctcZ_25_27_g011 ++ ctcZ_25_27_g012 ++ ctcZ_25_27_g013 ++ ctcZ_25_27_g014 ++ ctcZ_25_27_g015 ++ ctcZ_25_27_g016 ++ ctcZ_25_27_g017 ++ ctcZ_25_27_g018 ++ ctcZ_25_27_g019 ++ ctcZ_25_27_g020 ++ ctcZ_25_27_g021 ++ ctcZ_25_27_g022 ++ ctcZ_25_27_g023 ++ ctcZ_25_27_g024 ++ ctcZ_25_27_g025 ++ ctcZ_25_27_g026 ++ ctcZ_25_27_g027 ++ ctcZ_25_27_g028 ++ ctcZ_25_27_g029 ++ ctcZ_25_27_g030 ++ ctcZ_25_27_g031 ++ ctcZ_25_27_g032

theorem ctcZ_25_27_c04_ok : (ctcZ_25_27_c04).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c04, List.all_append, ctcZ_25_27_g001_ok, ctcZ_25_27_g002_ok, ctcZ_25_27_g003_ok, ctcZ_25_27_g004_ok, ctcZ_25_27_g005_ok, ctcZ_25_27_g006_ok, ctcZ_25_27_g007_ok, ctcZ_25_27_g008_ok, ctcZ_25_27_g009_ok, ctcZ_25_27_g010_ok, ctcZ_25_27_g011_ok, ctcZ_25_27_g012_ok, ctcZ_25_27_g013_ok, ctcZ_25_27_g014_ok, ctcZ_25_27_g015_ok, ctcZ_25_27_g016_ok, ctcZ_25_27_g017_ok, ctcZ_25_27_g018_ok, ctcZ_25_27_g019_ok, ctcZ_25_27_g020_ok, ctcZ_25_27_g021_ok, ctcZ_25_27_g022_ok, ctcZ_25_27_g023_ok, ctcZ_25_27_g024_ok, ctcZ_25_27_g025_ok, ctcZ_25_27_g026_ok, ctcZ_25_27_g027_ok, ctcZ_25_27_g028_ok, ctcZ_25_27_g029_ok, ctcZ_25_27_g030_ok, ctcZ_25_27_g031_ok, ctcZ_25_27_g032_ok, Bool.and_self]

def ctcZ_25_27_c05 : List CRun := ctcZ_25_27_g033 ++ ctcZ_25_27_g034 ++ ctcZ_25_27_g035 ++ ctcZ_25_27_g036 ++ ctcZ_25_27_g037 ++ ctcZ_25_27_g038 ++ ctcZ_25_27_g039 ++ ctcZ_25_27_g040 ++ ctcZ_25_27_g041 ++ ctcZ_25_27_g042 ++ ctcZ_25_27_g043 ++ ctcZ_25_27_g044 ++ ctcZ_25_27_g045 ++ ctcZ_25_27_g046 ++ ctcZ_25_27_g047 ++ ctcZ_25_27_g048 ++ ctcZ_25_27_g049 ++ ctcZ_25_27_g050 ++ ctcZ_25_27_g051 ++ ctcZ_25_27_g052 ++ ctcZ_25_27_g053 ++ ctcZ_25_27_g054 ++ ctcZ_25_27_g055 ++ ctcZ_25_27_g056 ++ ctcZ_25_27_g057 ++ ctcZ_25_27_g058 ++ ctcZ_25_27_g059 ++ ctcZ_25_27_g060 ++ ctcZ_25_27_g061 ++ ctcZ_25_27_g062 ++ ctcZ_25_27_g063 ++ ctcZ_25_27_g064

theorem ctcZ_25_27_c05_ok : (ctcZ_25_27_c05).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c05, List.all_append, ctcZ_25_27_g033_ok, ctcZ_25_27_g034_ok, ctcZ_25_27_g035_ok, ctcZ_25_27_g036_ok, ctcZ_25_27_g037_ok, ctcZ_25_27_g038_ok, ctcZ_25_27_g039_ok, ctcZ_25_27_g040_ok, ctcZ_25_27_g041_ok, ctcZ_25_27_g042_ok, ctcZ_25_27_g043_ok, ctcZ_25_27_g044_ok, ctcZ_25_27_g045_ok, ctcZ_25_27_g046_ok, ctcZ_25_27_g047_ok, ctcZ_25_27_g048_ok, ctcZ_25_27_g049_ok, ctcZ_25_27_g050_ok, ctcZ_25_27_g051_ok, ctcZ_25_27_g052_ok, ctcZ_25_27_g053_ok, ctcZ_25_27_g054_ok, ctcZ_25_27_g055_ok, ctcZ_25_27_g056_ok, ctcZ_25_27_g057_ok, ctcZ_25_27_g058_ok, ctcZ_25_27_g059_ok, ctcZ_25_27_g060_ok, ctcZ_25_27_g061_ok, ctcZ_25_27_g062_ok, ctcZ_25_27_g063_ok, ctcZ_25_27_g064_ok, Bool.and_self]

def ctcZ_25_27_c06 : List CRun := ctcZ_25_27_g065 ++ ctcZ_25_27_g066 ++ ctcZ_25_27_g067 ++ ctcZ_25_27_g068 ++ ctcZ_25_27_g069 ++ ctcZ_25_27_g070 ++ ctcZ_25_27_g071 ++ ctcZ_25_27_g072 ++ ctcZ_25_27_g073 ++ ctcZ_25_27_g074 ++ ctcZ_25_27_g075 ++ ctcZ_25_27_g076 ++ ctcZ_25_27_g077 ++ ctcZ_25_27_g078 ++ ctcZ_25_27_g079 ++ ctcZ_25_27_g080 ++ ctcZ_25_27_g081 ++ ctcZ_25_27_g082 ++ ctcZ_25_27_g083 ++ ctcZ_25_27_g084 ++ ctcZ_25_27_g085 ++ ctcZ_25_27_g086 ++ ctcZ_25_27_g087 ++ ctcZ_25_27_g088 ++ ctcZ_25_27_g089 ++ ctcZ_25_27_g090 ++ ctcZ_25_27_g091 ++ ctcZ_25_27_g092 ++ ctcZ_25_27_g093 ++ ctcZ_25_27_g094 ++ ctcZ_25_27_g095 ++ ctcZ_25_27_g096

theorem ctcZ_25_27_c06_ok : (ctcZ_25_27_c06).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c06, List.all_append, ctcZ_25_27_g065_ok, ctcZ_25_27_g066_ok, ctcZ_25_27_g067_ok, ctcZ_25_27_g068_ok, ctcZ_25_27_g069_ok, ctcZ_25_27_g070_ok, ctcZ_25_27_g071_ok, ctcZ_25_27_g072_ok, ctcZ_25_27_g073_ok, ctcZ_25_27_g074_ok, ctcZ_25_27_g075_ok, ctcZ_25_27_g076_ok, ctcZ_25_27_g077_ok, ctcZ_25_27_g078_ok, ctcZ_25_27_g079_ok, ctcZ_25_27_g080_ok, ctcZ_25_27_g081_ok, ctcZ_25_27_g082_ok, ctcZ_25_27_g083_ok, ctcZ_25_27_g084_ok, ctcZ_25_27_g085_ok, ctcZ_25_27_g086_ok, ctcZ_25_27_g087_ok, ctcZ_25_27_g088_ok, ctcZ_25_27_g089_ok, ctcZ_25_27_g090_ok, ctcZ_25_27_g091_ok, ctcZ_25_27_g092_ok, ctcZ_25_27_g093_ok, ctcZ_25_27_g094_ok, ctcZ_25_27_g095_ok, ctcZ_25_27_g096_ok, Bool.and_self]

def ctcZ_25_27_c07 : List CRun := ctcZ_25_27_g097 ++ ctcZ_25_27_g098 ++ ctcZ_25_27_g099 ++ ctcZ_25_27_g100 ++ ctcZ_25_27_g101 ++ ctcZ_25_27_g102 ++ ctcZ_25_27_g103 ++ ctcZ_25_27_g104 ++ ctcZ_25_27_g105 ++ ctcZ_25_27_g106 ++ ctcZ_25_27_g107 ++ ctcZ_25_27_g108 ++ ctcZ_25_27_g109 ++ ctcZ_25_27_g110 ++ ctcZ_25_27_g111 ++ ctcZ_25_27_g112 ++ ctcZ_25_27_g113 ++ ctcZ_25_27_g114 ++ ctcZ_25_27_g115 ++ ctcZ_25_27_g116 ++ ctcZ_25_27_g117 ++ ctcZ_25_27_g118 ++ ctcZ_25_27_g119 ++ ctcZ_25_27_g120 ++ ctcZ_25_27_g121 ++ ctcZ_25_27_g122 ++ ctcZ_25_27_g123 ++ ctcZ_25_27_g124 ++ ctcZ_25_27_g125 ++ ctcZ_25_27_g126 ++ ctcZ_25_27_g127 ++ ctcZ_25_27_g128

theorem ctcZ_25_27_c07_ok : (ctcZ_25_27_c07).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c07, List.all_append, ctcZ_25_27_g097_ok, ctcZ_25_27_g098_ok, ctcZ_25_27_g099_ok, ctcZ_25_27_g100_ok, ctcZ_25_27_g101_ok, ctcZ_25_27_g102_ok, ctcZ_25_27_g103_ok, ctcZ_25_27_g104_ok, ctcZ_25_27_g105_ok, ctcZ_25_27_g106_ok, ctcZ_25_27_g107_ok, ctcZ_25_27_g108_ok, ctcZ_25_27_g109_ok, ctcZ_25_27_g110_ok, ctcZ_25_27_g111_ok, ctcZ_25_27_g112_ok, ctcZ_25_27_g113_ok, ctcZ_25_27_g114_ok, ctcZ_25_27_g115_ok, ctcZ_25_27_g116_ok, ctcZ_25_27_g117_ok, ctcZ_25_27_g118_ok, ctcZ_25_27_g119_ok, ctcZ_25_27_g120_ok, ctcZ_25_27_g121_ok, ctcZ_25_27_g122_ok, ctcZ_25_27_g123_ok, ctcZ_25_27_g124_ok, ctcZ_25_27_g125_ok, ctcZ_25_27_g126_ok, ctcZ_25_27_g127_ok, ctcZ_25_27_g128_ok, Bool.and_self]

def ctcZ_25_27_c08 : List CRun := ctcZ_25_27_g129 ++ ctcZ_25_27_g130 ++ ctcZ_25_27_g131 ++ ctcZ_25_27_g132 ++ ctcZ_25_27_g133 ++ ctcZ_25_27_g134 ++ ctcZ_25_27_g135 ++ ctcZ_25_27_g136 ++ ctcZ_25_27_g137 ++ ctcZ_25_27_g138 ++ ctcZ_25_27_g139 ++ ctcZ_25_27_g140 ++ ctcZ_25_27_g141 ++ ctcZ_25_27_g142 ++ ctcZ_25_27_g143 ++ ctcZ_25_27_g144 ++ ctcZ_25_27_g145 ++ ctcZ_25_27_g146 ++ ctcZ_25_27_g147 ++ ctcZ_25_27_g148 ++ ctcZ_25_27_g149 ++ ctcZ_25_27_g150 ++ ctcZ_25_27_g151 ++ ctcZ_25_27_g152 ++ ctcZ_25_27_g153 ++ ctcZ_25_27_g154 ++ ctcZ_25_27_g155 ++ ctcZ_25_27_g156 ++ ctcZ_25_27_g157 ++ ctcZ_25_27_g158 ++ ctcZ_25_27_g159 ++ ctcZ_25_27_g160

theorem ctcZ_25_27_c08_ok : (ctcZ_25_27_c08).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c08, List.all_append, ctcZ_25_27_g129_ok, ctcZ_25_27_g130_ok, ctcZ_25_27_g131_ok, ctcZ_25_27_g132_ok, ctcZ_25_27_g133_ok, ctcZ_25_27_g134_ok, ctcZ_25_27_g135_ok, ctcZ_25_27_g136_ok, ctcZ_25_27_g137_ok, ctcZ_25_27_g138_ok, ctcZ_25_27_g139_ok, ctcZ_25_27_g140_ok, ctcZ_25_27_g141_ok, ctcZ_25_27_g142_ok, ctcZ_25_27_g143_ok, ctcZ_25_27_g144_ok, ctcZ_25_27_g145_ok, ctcZ_25_27_g146_ok, ctcZ_25_27_g147_ok, ctcZ_25_27_g148_ok, ctcZ_25_27_g149_ok, ctcZ_25_27_g150_ok, ctcZ_25_27_g151_ok, ctcZ_25_27_g152_ok, ctcZ_25_27_g153_ok, ctcZ_25_27_g154_ok, ctcZ_25_27_g155_ok, ctcZ_25_27_g156_ok, ctcZ_25_27_g157_ok, ctcZ_25_27_g158_ok, ctcZ_25_27_g159_ok, ctcZ_25_27_g160_ok, Bool.and_self]

def ctcZ_25_27_c09 : List CRun := ctcZ_25_27_g161 ++ ctcZ_25_27_g162 ++ ctcZ_25_27_g163 ++ ctcZ_25_27_g164 ++ ctcZ_25_27_g165 ++ ctcZ_25_27_g166 ++ ctcZ_25_27_g167 ++ ctcZ_25_27_g168 ++ ctcZ_25_27_g169 ++ ctcZ_25_27_g170 ++ ctcZ_25_27_g171 ++ ctcZ_25_27_g172 ++ ctcZ_25_27_g173 ++ ctcZ_25_27_g174 ++ ctcZ_25_27_g175 ++ ctcZ_25_27_g176 ++ ctcZ_25_27_g177 ++ ctcZ_25_27_g178 ++ ctcZ_25_27_g179 ++ ctcZ_25_27_g180 ++ ctcZ_25_27_g181 ++ ctcZ_25_27_g182 ++ ctcZ_25_27_g183 ++ ctcZ_25_27_g184 ++ ctcZ_25_27_g185 ++ ctcZ_25_27_g186 ++ ctcZ_25_27_g187 ++ ctcZ_25_27_g188 ++ ctcZ_25_27_g189 ++ ctcZ_25_27_g190 ++ ctcZ_25_27_g191 ++ ctcZ_25_27_g192

theorem ctcZ_25_27_c09_ok : (ctcZ_25_27_c09).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c09, List.all_append, ctcZ_25_27_g161_ok, ctcZ_25_27_g162_ok, ctcZ_25_27_g163_ok, ctcZ_25_27_g164_ok, ctcZ_25_27_g165_ok, ctcZ_25_27_g166_ok, ctcZ_25_27_g167_ok, ctcZ_25_27_g168_ok, ctcZ_25_27_g169_ok, ctcZ_25_27_g170_ok, ctcZ_25_27_g171_ok, ctcZ_25_27_g172_ok, ctcZ_25_27_g173_ok, ctcZ_25_27_g174_ok, ctcZ_25_27_g175_ok, ctcZ_25_27_g176_ok, ctcZ_25_27_g177_ok, ctcZ_25_27_g178_ok, ctcZ_25_27_g179_ok, ctcZ_25_27_g180_ok, ctcZ_25_27_g181_ok, ctcZ_25_27_g182_ok, ctcZ_25_27_g183_ok, ctcZ_25_27_g184_ok, ctcZ_25_27_g185_ok, ctcZ_25_27_g186_ok, ctcZ_25_27_g187_ok, ctcZ_25_27_g188_ok, ctcZ_25_27_g189_ok, ctcZ_25_27_g190_ok, ctcZ_25_27_g191_ok, ctcZ_25_27_g192_ok, Bool.and_self]

def ctcZ_25_27_c10 : List CRun := ctcZ_25_27_g193 ++ ctcZ_25_27_g194 ++ ctcZ_25_27_g195 ++ ctcZ_25_27_g196 ++ ctcZ_25_27_g197 ++ ctcZ_25_27_g198 ++ ctcZ_25_27_g199 ++ ctcZ_25_27_g200 ++ ctcZ_25_27_g201 ++ ctcZ_25_27_g202 ++ ctcZ_25_27_g203 ++ ctcZ_25_27_g204 ++ ctcZ_25_27_g205 ++ ctcZ_25_27_g206 ++ ctcZ_25_27_g207 ++ ctcZ_25_27_g208 ++ ctcZ_25_27_g209 ++ ctcZ_25_27_g210 ++ ctcZ_25_27_g211 ++ ctcZ_25_27_g212 ++ ctcZ_25_27_g213 ++ ctcZ_25_27_g214 ++ ctcZ_25_27_g215 ++ ctcZ_25_27_g216 ++ ctcZ_25_27_g217 ++ ctcZ_25_27_g218 ++ ctcZ_25_27_g219 ++ ctcZ_25_27_g220 ++ ctcZ_25_27_g221 ++ ctcZ_25_27_g222 ++ ctcZ_25_27_g223 ++ ctcZ_25_27_g224

theorem ctcZ_25_27_c10_ok : (ctcZ_25_27_c10).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c10, List.all_append, ctcZ_25_27_g193_ok, ctcZ_25_27_g194_ok, ctcZ_25_27_g195_ok, ctcZ_25_27_g196_ok, ctcZ_25_27_g197_ok, ctcZ_25_27_g198_ok, ctcZ_25_27_g199_ok, ctcZ_25_27_g200_ok, ctcZ_25_27_g201_ok, ctcZ_25_27_g202_ok, ctcZ_25_27_g203_ok, ctcZ_25_27_g204_ok, ctcZ_25_27_g205_ok, ctcZ_25_27_g206_ok, ctcZ_25_27_g207_ok, ctcZ_25_27_g208_ok, ctcZ_25_27_g209_ok, ctcZ_25_27_g210_ok, ctcZ_25_27_g211_ok, ctcZ_25_27_g212_ok, ctcZ_25_27_g213_ok, ctcZ_25_27_g214_ok, ctcZ_25_27_g215_ok, ctcZ_25_27_g216_ok, ctcZ_25_27_g217_ok, ctcZ_25_27_g218_ok, ctcZ_25_27_g219_ok, ctcZ_25_27_g220_ok, ctcZ_25_27_g221_ok, ctcZ_25_27_g222_ok, ctcZ_25_27_g223_ok, ctcZ_25_27_g224_ok, Bool.and_self]

def ctcZ_25_27_c11 : List CRun := ctcZ_25_27_g225 ++ ctcZ_25_27_g226 ++ ctcZ_25_27_g227 ++ ctcZ_25_27_g228 ++ ctcZ_25_27_g229 ++ ctcZ_25_27_g230 ++ ctcZ_25_27_g231 ++ ctcZ_25_27_g232 ++ ctcZ_25_27_g233 ++ ctcZ_25_27_g234 ++ ctcZ_25_27_g235 ++ ctcZ_25_27_g236 ++ ctcZ_25_27_g237 ++ ctcZ_25_27_g238 ++ ctcZ_25_27_g239 ++ ctcZ_25_27_g240 ++ ctcZ_25_27_g241 ++ ctcZ_25_27_g242 ++ ctcZ_25_27_g243 ++ ctcZ_25_27_g244 ++ ctcZ_25_27_g245 ++ ctcZ_25_27_g246 ++ ctcZ_25_27_g247 ++ ctcZ_25_27_g248 ++ ctcZ_25_27_g249 ++ ctcZ_25_27_c01 ++ ctcZ_25_27_c02 ++ ctcZ_25_27_c03

theorem ctcZ_25_27_c11_ok : (ctcZ_25_27_c11).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27_c11, List.all_append, ctcZ_25_27_g225_ok, ctcZ_25_27_g226_ok, ctcZ_25_27_g227_ok, ctcZ_25_27_g228_ok, ctcZ_25_27_g229_ok, ctcZ_25_27_g230_ok, ctcZ_25_27_g231_ok, ctcZ_25_27_g232_ok, ctcZ_25_27_g233_ok, ctcZ_25_27_g234_ok, ctcZ_25_27_g235_ok, ctcZ_25_27_g236_ok, ctcZ_25_27_g237_ok, ctcZ_25_27_g238_ok, ctcZ_25_27_g239_ok, ctcZ_25_27_g240_ok, ctcZ_25_27_g241_ok, ctcZ_25_27_g242_ok, ctcZ_25_27_g243_ok, ctcZ_25_27_g244_ok, ctcZ_25_27_g245_ok, ctcZ_25_27_g246_ok, ctcZ_25_27_g247_ok, ctcZ_25_27_g248_ok, ctcZ_25_27_g249_ok, ctcZ_25_27_c01_ok, ctcZ_25_27_c02_ok, ctcZ_25_27_c03_ok, Bool.and_self]

def ctcZ_25_27 : List CRun := ctcZ_25_27_c04 ++ ctcZ_25_27_c05 ++ ctcZ_25_27_c06 ++ ctcZ_25_27_c07 ++ ctcZ_25_27_c08 ++ ctcZ_25_27_c09 ++ ctcZ_25_27_c10 ++ ctcZ_25_27_c11

theorem ctcZ_25_27_ok : (ctcZ_25_27).all (ctcRunChk 25 27) = true := by
  simp only [ctcZ_25_27, List.all_append, ctcZ_25_27_c04_ok, ctcZ_25_27_c05_ok, ctcZ_25_27_c06_ok, ctcZ_25_27_c07_ok, ctcZ_25_27_c08_ok, ctcZ_25_27_c09_ok, ctcZ_25_27_c10_ok, ctcZ_25_27_c11_ok, Bool.and_self]

theorem ctcZ_25_27_covD : ctcCoverD 25 27 9 ctcZ_25_27 = true := by decide +kernel

theorem ctcZ_25_27_s01 : ctcSCd 25 27 9 ctcZ_25_27 0 false 0 0 = true := by decide +kernel

theorem ctcZ_25_27_s02 : ctcSCd 25 27 9 ctcZ_25_27 0 false 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s03 : ctcSCd 25 27 9 ctcZ_25_27 0 false 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s04 : ctcSEx 25 27 0 true 0 = true := by decide +kernel

theorem ctcZ_25_27_s05 : ctcSCd 25 27 9 ctcZ_25_27 0 true 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s06 : ctcSCd 25 27 9 ctcZ_25_27 0 true 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s07 : ctcSCd 25 27 9 ctcZ_25_27 0 true 3 0 = true := by decide +kernel

theorem ctcZ_25_27_s08 : ctcSCd 25 27 9 ctcZ_25_27 0 true 4 0 = true := by decide +kernel

theorem ctcZ_25_27_s09 : ctcSCd 25 27 9 ctcZ_25_27 1 false 0 0 = true := by decide +kernel

theorem ctcZ_25_27_s10 : ctcSCd 25 27 9 ctcZ_25_27 1 false 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s11 : ctcSCd 25 27 9 ctcZ_25_27 1 false 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s12 : ctcSEx 25 27 1 true 0 = true := by decide +kernel

theorem ctcZ_25_27_s13 : ctcSCd 25 27 9 ctcZ_25_27 1 true 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s14 : ctcSCd 25 27 9 ctcZ_25_27 1 true 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s15 : ctcSCd 25 27 9 ctcZ_25_27 1 true 3 0 = true := by decide +kernel

theorem ctcZ_25_27_s16 : ctcSCd 25 27 9 ctcZ_25_27 1 true 4 0 = true := by decide +kernel

theorem ctcZ_25_27_s17 : ctcSCd 25 27 9 ctcZ_25_27 2 false 0 0 = true := by decide +kernel

theorem ctcZ_25_27_s18 : ctcSCd 25 27 9 ctcZ_25_27 2 false 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s19 : ctcSCd 25 27 9 ctcZ_25_27 2 false 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s20 : ctcSEx 25 27 2 true 0 = true := by decide +kernel

theorem ctcZ_25_27_s21 : ctcSCd 25 27 9 ctcZ_25_27 2 true 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s22 : ctcSCd 25 27 9 ctcZ_25_27 2 true 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s23 : ctcSCd 25 27 9 ctcZ_25_27 2 true 3 0 = true := by decide +kernel

theorem ctcZ_25_27_s24 : ctcSCd 25 27 9 ctcZ_25_27 2 true 4 0 = true := by decide +kernel

theorem ctcZ_25_27_s25 : ctcSCd 25 27 9 ctcZ_25_27 3 false 0 0 = true := by decide +kernel

theorem ctcZ_25_27_s26 : ctcSCd 25 27 9 ctcZ_25_27 3 false 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s27 : ctcSCd 25 27 9 ctcZ_25_27 3 false 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s28 : ctcSEx 25 27 3 true 0 = true := by decide +kernel

theorem ctcZ_25_27_s29 : ctcSCd 25 27 9 ctcZ_25_27 3 true 1 0 = true := by decide +kernel

theorem ctcZ_25_27_s30 : ctcSCd 25 27 9 ctcZ_25_27 3 true 2 0 = true := by decide +kernel

theorem ctcZ_25_27_s31 : ctcSCd 25 27 9 ctcZ_25_27 3 true 3 0 = true := by decide +kernel

theorem ctcZ_25_27_s32 : ctcSCd 25 27 9 ctcZ_25_27 3 true 4 0 = true := by decide +kernel

theorem ctcZ_25_27_covS : ctcCoverS 25 27 9 ctcZ_25_27 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, true, 0), (0, true, 1), (0, true, 2), (0, true, 3), (0, true, 4), (1, false, 0), (1, false, 1), (1, false, 2), (1, true, 0), (1, true, 1), (1, true, 2), (1, true, 3), (1, true, 4), (2, false, 0), (2, false, 1), (2, false, 2), (2, true, 0), (2, true, 1), (2, true, 2), (2, true, 3), (2, true, 4), (3, false, 0), (3, false, 1), (3, false, 2), (3, true, 0), (3, true, 1), (3, true, 2), (3, true, 3), (3, true, 4)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s03)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_27_s04)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s06)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s08)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s09)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s10)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s11)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_27_s12)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s15)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s16)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s17)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s18)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s19)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_27_s20)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s21)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s24)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s25)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s26)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s27)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_27_s28)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s29)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s30)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s31)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_27_s32)
    ctc_all_nil))))))))))))))))))))))))))))))))

theorem ctcZ_25_27_dat : ctcPairData 25 27 = true := by decide +kernel

/-- **The pair (25,27)** for every face length. -/
theorem ctc_pairZ_25_27 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 25 27 :=
  ctc_pairOK_of_runs H Lmin 25 27 9 ctcZ_25_27 ctcZ_25_27_ok ctcZ_25_27_covD ctcZ_25_27_covS ctcZ_25_27_dat (by decide) (by decide)

#print axioms ctc_pairZ_25_27

end Erdos64.Planar.HK.S3.Tree
