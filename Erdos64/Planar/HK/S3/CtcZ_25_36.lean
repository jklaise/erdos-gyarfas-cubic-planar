/-
Erdős Problem 64 for cubic planar graphs: the pair (25,36) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_splitgen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_25_36_p01
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p02
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p03
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p04
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p05
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p06
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p07
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p08
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p09
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p10
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p11
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p12
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p13
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p14
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p15
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p16
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p17
public import Erdos64.Planar.HK.S3.CtcZ_25_36_p18
public import Erdos64.Planar.HK.S3.CtcZ_25_36_x01
public import Erdos64.Planar.HK.S3.CtcZ_25_36_x02
public import Erdos64.Planar.HK.S3.CtcZ_25_36_x03
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_25_36_c01 : List CRun := [ctcZ_25_36_r001, ctcZ_25_36_r002, ctcZ_25_36_r003, ctcZ_25_36_r004, ctcZ_25_36_r005, ctcZ_25_36_r006, ctcZ_25_36_r007, ctcZ_25_36_r008, ctcZ_25_36_r009, ctcZ_25_36_r010, ctcZ_25_36_r011, ctcZ_25_36_r012, ctcZ_25_36_r013, ctcZ_25_36_r014, ctcZ_25_36_r015, ctcZ_25_36_r016, ctcZ_25_36_r017, ctcZ_25_36_r018, ctcZ_25_36_r019, ctcZ_25_36_r020, ctcZ_25_36_r021, ctcZ_25_36_r022, ctcZ_25_36_r023, ctcZ_25_36_r024, ctcZ_25_36_r025, ctcZ_25_36_r026, ctcZ_25_36_r027, ctcZ_25_36_r028, ctcZ_25_36_r029, ctcZ_25_36_r030, ctcZ_25_36_r031, ctcZ_25_36_r032]

theorem ctcZ_25_36_c01_ok : (ctcZ_25_36_c01).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c01, List.all_cons, List.all_nil, ctcZ_25_36_r001_ok, ctcZ_25_36_r002_ok, ctcZ_25_36_r003_ok, ctcZ_25_36_r004_ok, ctcZ_25_36_r005_ok, ctcZ_25_36_r006_ok, ctcZ_25_36_r007_ok, ctcZ_25_36_r008_ok, ctcZ_25_36_r009_ok, ctcZ_25_36_r010_ok, ctcZ_25_36_r011_ok, ctcZ_25_36_r012_ok, ctcZ_25_36_r013_ok, ctcZ_25_36_r014_ok, ctcZ_25_36_r015_ok, ctcZ_25_36_r016_ok, ctcZ_25_36_r017_ok, ctcZ_25_36_r018_ok, ctcZ_25_36_r019_ok, ctcZ_25_36_r020_ok, ctcZ_25_36_r021_ok, ctcZ_25_36_r022_ok, ctcZ_25_36_r023_ok, ctcZ_25_36_r024_ok, ctcZ_25_36_r025_ok, ctcZ_25_36_r026_ok, ctcZ_25_36_r027_ok, ctcZ_25_36_r028_ok, ctcZ_25_36_r029_ok, ctcZ_25_36_r030_ok, ctcZ_25_36_r031_ok, ctcZ_25_36_r032_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_36_c02 : List CRun := [ctcZ_25_36_r033, ctcZ_25_36_r034, ctcZ_25_36_r035, ctcZ_25_36_r036, ctcZ_25_36_r037, ctcZ_25_36_r038, ctcZ_25_36_r039, ctcZ_25_36_r040, ctcZ_25_36_r041, ctcZ_25_36_r042, ctcZ_25_36_r043, ctcZ_25_36_r044, ctcZ_25_36_r045, ctcZ_25_36_r046, ctcZ_25_36_r047, ctcZ_25_36_r048, ctcZ_25_36_r049, ctcZ_25_36_r050, ctcZ_25_36_r051, ctcZ_25_36_r052, ctcZ_25_36_r053, ctcZ_25_36_r054, ctcZ_25_36_r055, ctcZ_25_36_r056, ctcZ_25_36_r057, ctcZ_25_36_r058, ctcZ_25_36_r059, ctcZ_25_36_r060, ctcZ_25_36_r061, ctcZ_25_36_r062, ctcZ_25_36_r063, ctcZ_25_36_r064]

theorem ctcZ_25_36_c02_ok : (ctcZ_25_36_c02).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c02, List.all_cons, List.all_nil, ctcZ_25_36_r033_ok, ctcZ_25_36_r034_ok, ctcZ_25_36_r035_ok, ctcZ_25_36_r036_ok, ctcZ_25_36_r037_ok, ctcZ_25_36_r038_ok, ctcZ_25_36_r039_ok, ctcZ_25_36_r040_ok, ctcZ_25_36_r041_ok, ctcZ_25_36_r042_ok, ctcZ_25_36_r043_ok, ctcZ_25_36_r044_ok, ctcZ_25_36_r045_ok, ctcZ_25_36_r046_ok, ctcZ_25_36_r047_ok, ctcZ_25_36_r048_ok, ctcZ_25_36_r049_ok, ctcZ_25_36_r050_ok, ctcZ_25_36_r051_ok, ctcZ_25_36_r052_ok, ctcZ_25_36_r053_ok, ctcZ_25_36_r054_ok, ctcZ_25_36_r055_ok, ctcZ_25_36_r056_ok, ctcZ_25_36_r057_ok, ctcZ_25_36_r058_ok, ctcZ_25_36_r059_ok, ctcZ_25_36_r060_ok, ctcZ_25_36_r061_ok, ctcZ_25_36_r062_ok, ctcZ_25_36_r063_ok, ctcZ_25_36_r064_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_36_c03 : List CRun := [ctcZ_25_36_r065, ctcZ_25_36_r066, ctcZ_25_36_r067, ctcZ_25_36_r068, ctcZ_25_36_r069, ctcZ_25_36_r070, ctcZ_25_36_r071, ctcZ_25_36_r072, ctcZ_25_36_r073, ctcZ_25_36_r074, ctcZ_25_36_r075, ctcZ_25_36_r076, ctcZ_25_36_r077, ctcZ_25_36_r078, ctcZ_25_36_r079, ctcZ_25_36_r080, ctcZ_25_36_r081, ctcZ_25_36_r082, ctcZ_25_36_r083, ctcZ_25_36_r084, ctcZ_25_36_r085, ctcZ_25_36_r086, ctcZ_25_36_r087, ctcZ_25_36_r088, ctcZ_25_36_r089]

theorem ctcZ_25_36_c03_ok : (ctcZ_25_36_c03).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c03, List.all_cons, List.all_nil, ctcZ_25_36_r065_ok, ctcZ_25_36_r066_ok, ctcZ_25_36_r067_ok, ctcZ_25_36_r068_ok, ctcZ_25_36_r069_ok, ctcZ_25_36_r070_ok, ctcZ_25_36_r071_ok, ctcZ_25_36_r072_ok, ctcZ_25_36_r073_ok, ctcZ_25_36_r074_ok, ctcZ_25_36_r075_ok, ctcZ_25_36_r076_ok, ctcZ_25_36_r077_ok, ctcZ_25_36_r078_ok, ctcZ_25_36_r079_ok, ctcZ_25_36_r080_ok, ctcZ_25_36_r081_ok, ctcZ_25_36_r082_ok, ctcZ_25_36_r083_ok, ctcZ_25_36_r084_ok, ctcZ_25_36_r085_ok, ctcZ_25_36_r086_ok, ctcZ_25_36_r087_ok, ctcZ_25_36_r088_ok, ctcZ_25_36_r089_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_36_c04 : List CRun := ctcZ_25_36_g001 ++ ctcZ_25_36_g002 ++ ctcZ_25_36_g003 ++ ctcZ_25_36_g004 ++ ctcZ_25_36_g005 ++ ctcZ_25_36_g006 ++ ctcZ_25_36_g007 ++ ctcZ_25_36_g008 ++ ctcZ_25_36_g009 ++ ctcZ_25_36_g010 ++ ctcZ_25_36_g011 ++ ctcZ_25_36_g012 ++ ctcZ_25_36_g013 ++ ctcZ_25_36_g014 ++ ctcZ_25_36_g015 ++ ctcZ_25_36_g016 ++ ctcZ_25_36_g017 ++ ctcZ_25_36_g018 ++ ctcZ_25_36_g019 ++ ctcZ_25_36_g020 ++ ctcZ_25_36_g021 ++ ctcZ_25_36_g022 ++ ctcZ_25_36_g023 ++ ctcZ_25_36_g024 ++ ctcZ_25_36_g025 ++ ctcZ_25_36_g026 ++ ctcZ_25_36_g027 ++ ctcZ_25_36_g028 ++ ctcZ_25_36_g029 ++ ctcZ_25_36_g030 ++ ctcZ_25_36_g031 ++ ctcZ_25_36_g032

theorem ctcZ_25_36_c04_ok : (ctcZ_25_36_c04).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c04, List.all_append, ctcZ_25_36_g001_ok, ctcZ_25_36_g002_ok, ctcZ_25_36_g003_ok, ctcZ_25_36_g004_ok, ctcZ_25_36_g005_ok, ctcZ_25_36_g006_ok, ctcZ_25_36_g007_ok, ctcZ_25_36_g008_ok, ctcZ_25_36_g009_ok, ctcZ_25_36_g010_ok, ctcZ_25_36_g011_ok, ctcZ_25_36_g012_ok, ctcZ_25_36_g013_ok, ctcZ_25_36_g014_ok, ctcZ_25_36_g015_ok, ctcZ_25_36_g016_ok, ctcZ_25_36_g017_ok, ctcZ_25_36_g018_ok, ctcZ_25_36_g019_ok, ctcZ_25_36_g020_ok, ctcZ_25_36_g021_ok, ctcZ_25_36_g022_ok, ctcZ_25_36_g023_ok, ctcZ_25_36_g024_ok, ctcZ_25_36_g025_ok, ctcZ_25_36_g026_ok, ctcZ_25_36_g027_ok, ctcZ_25_36_g028_ok, ctcZ_25_36_g029_ok, ctcZ_25_36_g030_ok, ctcZ_25_36_g031_ok, ctcZ_25_36_g032_ok, Bool.and_self]

def ctcZ_25_36_c05 : List CRun := ctcZ_25_36_g033 ++ ctcZ_25_36_g034 ++ ctcZ_25_36_g035 ++ ctcZ_25_36_g036 ++ ctcZ_25_36_g037 ++ ctcZ_25_36_g038 ++ ctcZ_25_36_g039 ++ ctcZ_25_36_g040 ++ ctcZ_25_36_g041 ++ ctcZ_25_36_g042 ++ ctcZ_25_36_g043 ++ ctcZ_25_36_g044 ++ ctcZ_25_36_g045 ++ ctcZ_25_36_g046 ++ ctcZ_25_36_g047 ++ ctcZ_25_36_g048 ++ ctcZ_25_36_g049 ++ ctcZ_25_36_g050 ++ ctcZ_25_36_g051 ++ ctcZ_25_36_g052 ++ ctcZ_25_36_g053 ++ ctcZ_25_36_g054 ++ ctcZ_25_36_g055 ++ ctcZ_25_36_g056 ++ ctcZ_25_36_g057 ++ ctcZ_25_36_g058 ++ ctcZ_25_36_g059 ++ ctcZ_25_36_g060 ++ ctcZ_25_36_g061 ++ ctcZ_25_36_g062 ++ ctcZ_25_36_g063 ++ ctcZ_25_36_g064

theorem ctcZ_25_36_c05_ok : (ctcZ_25_36_c05).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c05, List.all_append, ctcZ_25_36_g033_ok, ctcZ_25_36_g034_ok, ctcZ_25_36_g035_ok, ctcZ_25_36_g036_ok, ctcZ_25_36_g037_ok, ctcZ_25_36_g038_ok, ctcZ_25_36_g039_ok, ctcZ_25_36_g040_ok, ctcZ_25_36_g041_ok, ctcZ_25_36_g042_ok, ctcZ_25_36_g043_ok, ctcZ_25_36_g044_ok, ctcZ_25_36_g045_ok, ctcZ_25_36_g046_ok, ctcZ_25_36_g047_ok, ctcZ_25_36_g048_ok, ctcZ_25_36_g049_ok, ctcZ_25_36_g050_ok, ctcZ_25_36_g051_ok, ctcZ_25_36_g052_ok, ctcZ_25_36_g053_ok, ctcZ_25_36_g054_ok, ctcZ_25_36_g055_ok, ctcZ_25_36_g056_ok, ctcZ_25_36_g057_ok, ctcZ_25_36_g058_ok, ctcZ_25_36_g059_ok, ctcZ_25_36_g060_ok, ctcZ_25_36_g061_ok, ctcZ_25_36_g062_ok, ctcZ_25_36_g063_ok, ctcZ_25_36_g064_ok, Bool.and_self]

def ctcZ_25_36_c06 : List CRun := ctcZ_25_36_g065 ++ ctcZ_25_36_g066 ++ ctcZ_25_36_g067 ++ ctcZ_25_36_g068 ++ ctcZ_25_36_g069 ++ ctcZ_25_36_g070 ++ ctcZ_25_36_g071 ++ ctcZ_25_36_g072 ++ ctcZ_25_36_g073 ++ ctcZ_25_36_g074 ++ ctcZ_25_36_g075 ++ ctcZ_25_36_g076 ++ ctcZ_25_36_g077 ++ ctcZ_25_36_g078 ++ ctcZ_25_36_g079 ++ ctcZ_25_36_g080 ++ ctcZ_25_36_g081 ++ ctcZ_25_36_g082 ++ ctcZ_25_36_g083 ++ ctcZ_25_36_g084 ++ ctcZ_25_36_g085 ++ ctcZ_25_36_g086 ++ ctcZ_25_36_g087 ++ ctcZ_25_36_g088 ++ ctcZ_25_36_g089 ++ ctcZ_25_36_g090 ++ ctcZ_25_36_g091 ++ ctcZ_25_36_g092 ++ ctcZ_25_36_g093 ++ ctcZ_25_36_g094 ++ ctcZ_25_36_g095 ++ ctcZ_25_36_g096

theorem ctcZ_25_36_c06_ok : (ctcZ_25_36_c06).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c06, List.all_append, ctcZ_25_36_g065_ok, ctcZ_25_36_g066_ok, ctcZ_25_36_g067_ok, ctcZ_25_36_g068_ok, ctcZ_25_36_g069_ok, ctcZ_25_36_g070_ok, ctcZ_25_36_g071_ok, ctcZ_25_36_g072_ok, ctcZ_25_36_g073_ok, ctcZ_25_36_g074_ok, ctcZ_25_36_g075_ok, ctcZ_25_36_g076_ok, ctcZ_25_36_g077_ok, ctcZ_25_36_g078_ok, ctcZ_25_36_g079_ok, ctcZ_25_36_g080_ok, ctcZ_25_36_g081_ok, ctcZ_25_36_g082_ok, ctcZ_25_36_g083_ok, ctcZ_25_36_g084_ok, ctcZ_25_36_g085_ok, ctcZ_25_36_g086_ok, ctcZ_25_36_g087_ok, ctcZ_25_36_g088_ok, ctcZ_25_36_g089_ok, ctcZ_25_36_g090_ok, ctcZ_25_36_g091_ok, ctcZ_25_36_g092_ok, ctcZ_25_36_g093_ok, ctcZ_25_36_g094_ok, ctcZ_25_36_g095_ok, ctcZ_25_36_g096_ok, Bool.and_self]

def ctcZ_25_36_c07 : List CRun := ctcZ_25_36_g097 ++ ctcZ_25_36_g098 ++ ctcZ_25_36_g099 ++ ctcZ_25_36_g100 ++ ctcZ_25_36_g101 ++ ctcZ_25_36_g102 ++ ctcZ_25_36_g103 ++ ctcZ_25_36_g104 ++ ctcZ_25_36_g105 ++ ctcZ_25_36_g106 ++ ctcZ_25_36_g107 ++ ctcZ_25_36_g108 ++ ctcZ_25_36_g109 ++ ctcZ_25_36_g110 ++ ctcZ_25_36_g111 ++ ctcZ_25_36_g112 ++ ctcZ_25_36_g113 ++ ctcZ_25_36_g114 ++ ctcZ_25_36_g115 ++ ctcZ_25_36_g116 ++ ctcZ_25_36_g117 ++ ctcZ_25_36_g118 ++ ctcZ_25_36_g119 ++ ctcZ_25_36_g120 ++ ctcZ_25_36_g121 ++ ctcZ_25_36_g122 ++ ctcZ_25_36_g123 ++ ctcZ_25_36_g124 ++ ctcZ_25_36_g125 ++ ctcZ_25_36_g126 ++ ctcZ_25_36_g127 ++ ctcZ_25_36_g128

theorem ctcZ_25_36_c07_ok : (ctcZ_25_36_c07).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c07, List.all_append, ctcZ_25_36_g097_ok, ctcZ_25_36_g098_ok, ctcZ_25_36_g099_ok, ctcZ_25_36_g100_ok, ctcZ_25_36_g101_ok, ctcZ_25_36_g102_ok, ctcZ_25_36_g103_ok, ctcZ_25_36_g104_ok, ctcZ_25_36_g105_ok, ctcZ_25_36_g106_ok, ctcZ_25_36_g107_ok, ctcZ_25_36_g108_ok, ctcZ_25_36_g109_ok, ctcZ_25_36_g110_ok, ctcZ_25_36_g111_ok, ctcZ_25_36_g112_ok, ctcZ_25_36_g113_ok, ctcZ_25_36_g114_ok, ctcZ_25_36_g115_ok, ctcZ_25_36_g116_ok, ctcZ_25_36_g117_ok, ctcZ_25_36_g118_ok, ctcZ_25_36_g119_ok, ctcZ_25_36_g120_ok, ctcZ_25_36_g121_ok, ctcZ_25_36_g122_ok, ctcZ_25_36_g123_ok, ctcZ_25_36_g124_ok, ctcZ_25_36_g125_ok, ctcZ_25_36_g126_ok, ctcZ_25_36_g127_ok, ctcZ_25_36_g128_ok, Bool.and_self]

def ctcZ_25_36_c08 : List CRun := ctcZ_25_36_g129 ++ ctcZ_25_36_g130 ++ ctcZ_25_36_g131 ++ ctcZ_25_36_g132 ++ ctcZ_25_36_g133 ++ ctcZ_25_36_g134 ++ ctcZ_25_36_g135 ++ ctcZ_25_36_g136 ++ ctcZ_25_36_g137 ++ ctcZ_25_36_g138 ++ ctcZ_25_36_g139 ++ ctcZ_25_36_g140 ++ ctcZ_25_36_g141 ++ ctcZ_25_36_g142 ++ ctcZ_25_36_g143 ++ ctcZ_25_36_g144 ++ ctcZ_25_36_g145 ++ ctcZ_25_36_g146 ++ ctcZ_25_36_g147 ++ ctcZ_25_36_g148 ++ ctcZ_25_36_g149 ++ ctcZ_25_36_g150 ++ ctcZ_25_36_g151 ++ ctcZ_25_36_g152 ++ ctcZ_25_36_g153 ++ ctcZ_25_36_g154 ++ ctcZ_25_36_g155 ++ ctcZ_25_36_g156 ++ ctcZ_25_36_g157 ++ ctcZ_25_36_g158 ++ ctcZ_25_36_g159 ++ ctcZ_25_36_g160

theorem ctcZ_25_36_c08_ok : (ctcZ_25_36_c08).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c08, List.all_append, ctcZ_25_36_g129_ok, ctcZ_25_36_g130_ok, ctcZ_25_36_g131_ok, ctcZ_25_36_g132_ok, ctcZ_25_36_g133_ok, ctcZ_25_36_g134_ok, ctcZ_25_36_g135_ok, ctcZ_25_36_g136_ok, ctcZ_25_36_g137_ok, ctcZ_25_36_g138_ok, ctcZ_25_36_g139_ok, ctcZ_25_36_g140_ok, ctcZ_25_36_g141_ok, ctcZ_25_36_g142_ok, ctcZ_25_36_g143_ok, ctcZ_25_36_g144_ok, ctcZ_25_36_g145_ok, ctcZ_25_36_g146_ok, ctcZ_25_36_g147_ok, ctcZ_25_36_g148_ok, ctcZ_25_36_g149_ok, ctcZ_25_36_g150_ok, ctcZ_25_36_g151_ok, ctcZ_25_36_g152_ok, ctcZ_25_36_g153_ok, ctcZ_25_36_g154_ok, ctcZ_25_36_g155_ok, ctcZ_25_36_g156_ok, ctcZ_25_36_g157_ok, ctcZ_25_36_g158_ok, ctcZ_25_36_g159_ok, ctcZ_25_36_g160_ok, Bool.and_self]

def ctcZ_25_36_c09 : List CRun := ctcZ_25_36_g161 ++ ctcZ_25_36_g162 ++ ctcZ_25_36_g163 ++ ctcZ_25_36_g164 ++ ctcZ_25_36_g165 ++ ctcZ_25_36_g166 ++ ctcZ_25_36_g167 ++ ctcZ_25_36_g168 ++ ctcZ_25_36_g169 ++ ctcZ_25_36_c01 ++ ctcZ_25_36_c02 ++ ctcZ_25_36_c03

theorem ctcZ_25_36_c09_ok : (ctcZ_25_36_c09).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36_c09, List.all_append, ctcZ_25_36_g161_ok, ctcZ_25_36_g162_ok, ctcZ_25_36_g163_ok, ctcZ_25_36_g164_ok, ctcZ_25_36_g165_ok, ctcZ_25_36_g166_ok, ctcZ_25_36_g167_ok, ctcZ_25_36_g168_ok, ctcZ_25_36_g169_ok, ctcZ_25_36_c01_ok, ctcZ_25_36_c02_ok, ctcZ_25_36_c03_ok, Bool.and_self]

def ctcZ_25_36 : List CRun := ctcZ_25_36_c04 ++ ctcZ_25_36_c05 ++ ctcZ_25_36_c06 ++ ctcZ_25_36_c07 ++ ctcZ_25_36_c08 ++ ctcZ_25_36_c09

theorem ctcZ_25_36_ok : (ctcZ_25_36).all (ctcRunChk 25 36) = true := by
  simp only [ctcZ_25_36, List.all_append, ctcZ_25_36_c04_ok, ctcZ_25_36_c05_ok, ctcZ_25_36_c06_ok, ctcZ_25_36_c07_ok, ctcZ_25_36_c08_ok, ctcZ_25_36_c09_ok, Bool.and_self]

theorem ctcZ_25_36_covD : ctcCoverD 25 36 7 ctcZ_25_36 = true := by decide +kernel

theorem ctcZ_25_36_s01 : ctcSCd 25 36 7 ctcZ_25_36 0 false 0 0 = true := by decide +kernel

theorem ctcZ_25_36_s02 : ctcSCd 25 36 7 ctcZ_25_36 0 false 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s03 : ctcSCd 25 36 7 ctcZ_25_36 0 false 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s04 : ctcSEx 25 36 0 true 0 = true := by decide +kernel

theorem ctcZ_25_36_s05 : ctcSCd 25 36 7 ctcZ_25_36 0 true 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s06 : ctcSCd 25 36 7 ctcZ_25_36 0 true 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s07 : ctcSCd 25 36 7 ctcZ_25_36 1 false 0 0 = true := by decide +kernel

theorem ctcZ_25_36_s08 : ctcSCd 25 36 7 ctcZ_25_36 1 false 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s09 : ctcSCd 25 36 7 ctcZ_25_36 1 false 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s10 : ctcSEx 25 36 1 true 0 = true := by decide +kernel

theorem ctcZ_25_36_s11 : ctcSCd 25 36 7 ctcZ_25_36 1 true 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s12 : ctcSCd 25 36 7 ctcZ_25_36 1 true 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s13 : ctcSCd 25 36 7 ctcZ_25_36 2 false 0 0 = true := by decide +kernel

theorem ctcZ_25_36_s14 : ctcSCd 25 36 7 ctcZ_25_36 2 false 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s15 : ctcSCd 25 36 7 ctcZ_25_36 2 false 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s16 : ctcSEx 25 36 2 true 0 = true := by decide +kernel

theorem ctcZ_25_36_s17 : ctcSCd 25 36 7 ctcZ_25_36 2 true 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s18 : ctcSCd 25 36 7 ctcZ_25_36 2 true 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s19 : ctcSCd 25 36 7 ctcZ_25_36 3 false 0 0 = true := by decide +kernel

theorem ctcZ_25_36_s20 : ctcSCd 25 36 7 ctcZ_25_36 3 false 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s21 : ctcSCd 25 36 7 ctcZ_25_36 3 false 2 0 = true := by decide +kernel

theorem ctcZ_25_36_s22 : ctcSEx 25 36 3 true 0 = true := by decide +kernel

theorem ctcZ_25_36_s23 : ctcSCd 25 36 7 ctcZ_25_36 3 true 1 0 = true := by decide +kernel

theorem ctcZ_25_36_s24 : ctcSCd 25 36 7 ctcZ_25_36 3 true 2 0 = true := by decide +kernel

theorem ctcZ_25_36_covS : ctcCoverS 25 36 7 ctcZ_25_36 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, true, 0), (0, true, 1), (0, true, 2), (1, false, 0), (1, false, 1), (1, false, 2), (1, true, 0), (1, true, 1), (1, true, 2), (2, false, 0), (2, false, 1), (2, false, 2), (2, true, 0), (2, true, 1), (2, true, 2), (3, false, 0), (3, false, 1), (3, false, 2), (3, true, 0), (3, true, 1), (3, true, 2)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s03)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_36_s04)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s06)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s08)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s09)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_36_s10)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s11)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s12)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s15)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_36_s16)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s17)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s18)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s19)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s20)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s21)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_36_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_36_s24)
    ctc_all_nil))))))))))))))))))))))))

theorem ctcZ_25_36_dat : ctcPairData 25 36 = true := by decide +kernel

/-- **The pair (25,36)** for every face length. -/
theorem ctc_pairZ_25_36 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 25 36 :=
  ctc_pairOK_of_runs H Lmin 25 36 7 ctcZ_25_36 ctcZ_25_36_ok ctcZ_25_36_covD ctcZ_25_36_covS ctcZ_25_36_dat (by decide) (by decide)

#print axioms ctc_pairZ_25_36

end Erdos64.Planar.HK.S3.Tree
