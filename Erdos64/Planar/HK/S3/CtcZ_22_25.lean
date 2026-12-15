/-
Erdős Problem 64 for cubic planar graphs: the pair (22,25) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_splitgen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_22_25_p01
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p02
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p03
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p04
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p05
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p06
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p07
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p08
public import Erdos64.Planar.HK.S3.CtcZ_22_25_p09
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x01
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x02
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x03
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x04
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x05
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x06
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x07
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x08
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x09
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x10
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x11
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x12
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x13
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x14
public import Erdos64.Planar.HK.S3.CtcZ_22_25_x15
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_22_25_c01 : List CRun := [ctcZ_22_25_r001, ctcZ_22_25_r002, ctcZ_22_25_r003, ctcZ_22_25_r004, ctcZ_22_25_r005, ctcZ_22_25_r006, ctcZ_22_25_r007, ctcZ_22_25_r008, ctcZ_22_25_r009, ctcZ_22_25_r010, ctcZ_22_25_r011, ctcZ_22_25_r012, ctcZ_22_25_r013, ctcZ_22_25_r014, ctcZ_22_25_r015, ctcZ_22_25_r016, ctcZ_22_25_r017, ctcZ_22_25_r018, ctcZ_22_25_r019, ctcZ_22_25_r020, ctcZ_22_25_r021, ctcZ_22_25_r022, ctcZ_22_25_r023, ctcZ_22_25_r024, ctcZ_22_25_r025, ctcZ_22_25_r026, ctcZ_22_25_r027, ctcZ_22_25_r028, ctcZ_22_25_r029, ctcZ_22_25_r030, ctcZ_22_25_r031, ctcZ_22_25_r032]

theorem ctcZ_22_25_c01_ok : (ctcZ_22_25_c01).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c01, List.all_cons, List.all_nil, ctcZ_22_25_r001_ok, ctcZ_22_25_r002_ok, ctcZ_22_25_r003_ok, ctcZ_22_25_r004_ok, ctcZ_22_25_r005_ok, ctcZ_22_25_r006_ok, ctcZ_22_25_r007_ok, ctcZ_22_25_r008_ok, ctcZ_22_25_r009_ok, ctcZ_22_25_r010_ok, ctcZ_22_25_r011_ok, ctcZ_22_25_r012_ok, ctcZ_22_25_r013_ok, ctcZ_22_25_r014_ok, ctcZ_22_25_r015_ok, ctcZ_22_25_r016_ok, ctcZ_22_25_r017_ok, ctcZ_22_25_r018_ok, ctcZ_22_25_r019_ok, ctcZ_22_25_r020_ok, ctcZ_22_25_r021_ok, ctcZ_22_25_r022_ok, ctcZ_22_25_r023_ok, ctcZ_22_25_r024_ok, ctcZ_22_25_r025_ok, ctcZ_22_25_r026_ok, ctcZ_22_25_r027_ok, ctcZ_22_25_r028_ok, ctcZ_22_25_r029_ok, ctcZ_22_25_r030_ok, ctcZ_22_25_r031_ok, ctcZ_22_25_r032_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c02 : List CRun := [ctcZ_22_25_r033, ctcZ_22_25_r034, ctcZ_22_25_r035, ctcZ_22_25_r036, ctcZ_22_25_r037, ctcZ_22_25_r038, ctcZ_22_25_r039, ctcZ_22_25_r040, ctcZ_22_25_r041, ctcZ_22_25_r042, ctcZ_22_25_r043, ctcZ_22_25_r044, ctcZ_22_25_r045, ctcZ_22_25_r046, ctcZ_22_25_r047, ctcZ_22_25_r048, ctcZ_22_25_r049, ctcZ_22_25_r050, ctcZ_22_25_r051, ctcZ_22_25_r052, ctcZ_22_25_r053, ctcZ_22_25_r054, ctcZ_22_25_r055, ctcZ_22_25_r056, ctcZ_22_25_r057, ctcZ_22_25_r058, ctcZ_22_25_r059, ctcZ_22_25_r060, ctcZ_22_25_r061, ctcZ_22_25_r062, ctcZ_22_25_r063, ctcZ_22_25_r064]

theorem ctcZ_22_25_c02_ok : (ctcZ_22_25_c02).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c02, List.all_cons, List.all_nil, ctcZ_22_25_r033_ok, ctcZ_22_25_r034_ok, ctcZ_22_25_r035_ok, ctcZ_22_25_r036_ok, ctcZ_22_25_r037_ok, ctcZ_22_25_r038_ok, ctcZ_22_25_r039_ok, ctcZ_22_25_r040_ok, ctcZ_22_25_r041_ok, ctcZ_22_25_r042_ok, ctcZ_22_25_r043_ok, ctcZ_22_25_r044_ok, ctcZ_22_25_r045_ok, ctcZ_22_25_r046_ok, ctcZ_22_25_r047_ok, ctcZ_22_25_r048_ok, ctcZ_22_25_r049_ok, ctcZ_22_25_r050_ok, ctcZ_22_25_r051_ok, ctcZ_22_25_r052_ok, ctcZ_22_25_r053_ok, ctcZ_22_25_r054_ok, ctcZ_22_25_r055_ok, ctcZ_22_25_r056_ok, ctcZ_22_25_r057_ok, ctcZ_22_25_r058_ok, ctcZ_22_25_r059_ok, ctcZ_22_25_r060_ok, ctcZ_22_25_r061_ok, ctcZ_22_25_r062_ok, ctcZ_22_25_r063_ok, ctcZ_22_25_r064_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c03 : List CRun := [ctcZ_22_25_r065, ctcZ_22_25_r066, ctcZ_22_25_r067, ctcZ_22_25_r068, ctcZ_22_25_r069, ctcZ_22_25_r070, ctcZ_22_25_r071, ctcZ_22_25_r072, ctcZ_22_25_r073, ctcZ_22_25_r074, ctcZ_22_25_r075, ctcZ_22_25_r076, ctcZ_22_25_r077, ctcZ_22_25_r078, ctcZ_22_25_r079, ctcZ_22_25_r080, ctcZ_22_25_r081, ctcZ_22_25_r082, ctcZ_22_25_r083, ctcZ_22_25_r084, ctcZ_22_25_r085, ctcZ_22_25_r086, ctcZ_22_25_r087, ctcZ_22_25_r088, ctcZ_22_25_r089, ctcZ_22_25_r090, ctcZ_22_25_r091, ctcZ_22_25_r092, ctcZ_22_25_r093, ctcZ_22_25_r094, ctcZ_22_25_r095, ctcZ_22_25_r096]

theorem ctcZ_22_25_c03_ok : (ctcZ_22_25_c03).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c03, List.all_cons, List.all_nil, ctcZ_22_25_r065_ok, ctcZ_22_25_r066_ok, ctcZ_22_25_r067_ok, ctcZ_22_25_r068_ok, ctcZ_22_25_r069_ok, ctcZ_22_25_r070_ok, ctcZ_22_25_r071_ok, ctcZ_22_25_r072_ok, ctcZ_22_25_r073_ok, ctcZ_22_25_r074_ok, ctcZ_22_25_r075_ok, ctcZ_22_25_r076_ok, ctcZ_22_25_r077_ok, ctcZ_22_25_r078_ok, ctcZ_22_25_r079_ok, ctcZ_22_25_r080_ok, ctcZ_22_25_r081_ok, ctcZ_22_25_r082_ok, ctcZ_22_25_r083_ok, ctcZ_22_25_r084_ok, ctcZ_22_25_r085_ok, ctcZ_22_25_r086_ok, ctcZ_22_25_r087_ok, ctcZ_22_25_r088_ok, ctcZ_22_25_r089_ok, ctcZ_22_25_r090_ok, ctcZ_22_25_r091_ok, ctcZ_22_25_r092_ok, ctcZ_22_25_r093_ok, ctcZ_22_25_r094_ok, ctcZ_22_25_r095_ok, ctcZ_22_25_r096_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c04 : List CRun := [ctcZ_22_25_r097, ctcZ_22_25_r098, ctcZ_22_25_r099, ctcZ_22_25_r100, ctcZ_22_25_r101, ctcZ_22_25_r102, ctcZ_22_25_r103, ctcZ_22_25_r104, ctcZ_22_25_r105, ctcZ_22_25_r106, ctcZ_22_25_r107, ctcZ_22_25_r108, ctcZ_22_25_r109, ctcZ_22_25_r110, ctcZ_22_25_r111, ctcZ_22_25_r112, ctcZ_22_25_r113, ctcZ_22_25_r114, ctcZ_22_25_r115, ctcZ_22_25_r116, ctcZ_22_25_r117, ctcZ_22_25_r118, ctcZ_22_25_r119, ctcZ_22_25_r120, ctcZ_22_25_r121, ctcZ_22_25_r122, ctcZ_22_25_r123, ctcZ_22_25_r124, ctcZ_22_25_r125, ctcZ_22_25_r126, ctcZ_22_25_r127, ctcZ_22_25_r128]

theorem ctcZ_22_25_c04_ok : (ctcZ_22_25_c04).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c04, List.all_cons, List.all_nil, ctcZ_22_25_r097_ok, ctcZ_22_25_r098_ok, ctcZ_22_25_r099_ok, ctcZ_22_25_r100_ok, ctcZ_22_25_r101_ok, ctcZ_22_25_r102_ok, ctcZ_22_25_r103_ok, ctcZ_22_25_r104_ok, ctcZ_22_25_r105_ok, ctcZ_22_25_r106_ok, ctcZ_22_25_r107_ok, ctcZ_22_25_r108_ok, ctcZ_22_25_r109_ok, ctcZ_22_25_r110_ok, ctcZ_22_25_r111_ok, ctcZ_22_25_r112_ok, ctcZ_22_25_r113_ok, ctcZ_22_25_r114_ok, ctcZ_22_25_r115_ok, ctcZ_22_25_r116_ok, ctcZ_22_25_r117_ok, ctcZ_22_25_r118_ok, ctcZ_22_25_r119_ok, ctcZ_22_25_r120_ok, ctcZ_22_25_r121_ok, ctcZ_22_25_r122_ok, ctcZ_22_25_r123_ok, ctcZ_22_25_r124_ok, ctcZ_22_25_r125_ok, ctcZ_22_25_r126_ok, ctcZ_22_25_r127_ok, ctcZ_22_25_r128_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c05 : List CRun := [ctcZ_22_25_r129, ctcZ_22_25_r130, ctcZ_22_25_r131, ctcZ_22_25_r132, ctcZ_22_25_r133, ctcZ_22_25_r134, ctcZ_22_25_r135, ctcZ_22_25_r136, ctcZ_22_25_r137, ctcZ_22_25_r138, ctcZ_22_25_r139, ctcZ_22_25_r140, ctcZ_22_25_r141, ctcZ_22_25_r142, ctcZ_22_25_r143, ctcZ_22_25_r144, ctcZ_22_25_r145, ctcZ_22_25_r146, ctcZ_22_25_r147, ctcZ_22_25_r148, ctcZ_22_25_r149, ctcZ_22_25_r150, ctcZ_22_25_r151, ctcZ_22_25_r152, ctcZ_22_25_r153, ctcZ_22_25_r154, ctcZ_22_25_r155, ctcZ_22_25_r156, ctcZ_22_25_r157, ctcZ_22_25_r158, ctcZ_22_25_r159, ctcZ_22_25_r160]

theorem ctcZ_22_25_c05_ok : (ctcZ_22_25_c05).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c05, List.all_cons, List.all_nil, ctcZ_22_25_r129_ok, ctcZ_22_25_r130_ok, ctcZ_22_25_r131_ok, ctcZ_22_25_r132_ok, ctcZ_22_25_r133_ok, ctcZ_22_25_r134_ok, ctcZ_22_25_r135_ok, ctcZ_22_25_r136_ok, ctcZ_22_25_r137_ok, ctcZ_22_25_r138_ok, ctcZ_22_25_r139_ok, ctcZ_22_25_r140_ok, ctcZ_22_25_r141_ok, ctcZ_22_25_r142_ok, ctcZ_22_25_r143_ok, ctcZ_22_25_r144_ok, ctcZ_22_25_r145_ok, ctcZ_22_25_r146_ok, ctcZ_22_25_r147_ok, ctcZ_22_25_r148_ok, ctcZ_22_25_r149_ok, ctcZ_22_25_r150_ok, ctcZ_22_25_r151_ok, ctcZ_22_25_r152_ok, ctcZ_22_25_r153_ok, ctcZ_22_25_r154_ok, ctcZ_22_25_r155_ok, ctcZ_22_25_r156_ok, ctcZ_22_25_r157_ok, ctcZ_22_25_r158_ok, ctcZ_22_25_r159_ok, ctcZ_22_25_r160_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c06 : List CRun := [ctcZ_22_25_r161, ctcZ_22_25_r162, ctcZ_22_25_r163, ctcZ_22_25_r164, ctcZ_22_25_r165, ctcZ_22_25_r166, ctcZ_22_25_r167, ctcZ_22_25_r168, ctcZ_22_25_r169, ctcZ_22_25_r170, ctcZ_22_25_r171, ctcZ_22_25_r172, ctcZ_22_25_r173, ctcZ_22_25_r174, ctcZ_22_25_r175, ctcZ_22_25_r176, ctcZ_22_25_r177, ctcZ_22_25_r178, ctcZ_22_25_r179, ctcZ_22_25_r180, ctcZ_22_25_r181, ctcZ_22_25_r182, ctcZ_22_25_r183, ctcZ_22_25_r184, ctcZ_22_25_r185, ctcZ_22_25_r186, ctcZ_22_25_r187, ctcZ_22_25_r188, ctcZ_22_25_r189, ctcZ_22_25_r190, ctcZ_22_25_r191, ctcZ_22_25_r192]

theorem ctcZ_22_25_c06_ok : (ctcZ_22_25_c06).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c06, List.all_cons, List.all_nil, ctcZ_22_25_r161_ok, ctcZ_22_25_r162_ok, ctcZ_22_25_r163_ok, ctcZ_22_25_r164_ok, ctcZ_22_25_r165_ok, ctcZ_22_25_r166_ok, ctcZ_22_25_r167_ok, ctcZ_22_25_r168_ok, ctcZ_22_25_r169_ok, ctcZ_22_25_r170_ok, ctcZ_22_25_r171_ok, ctcZ_22_25_r172_ok, ctcZ_22_25_r173_ok, ctcZ_22_25_r174_ok, ctcZ_22_25_r175_ok, ctcZ_22_25_r176_ok, ctcZ_22_25_r177_ok, ctcZ_22_25_r178_ok, ctcZ_22_25_r179_ok, ctcZ_22_25_r180_ok, ctcZ_22_25_r181_ok, ctcZ_22_25_r182_ok, ctcZ_22_25_r183_ok, ctcZ_22_25_r184_ok, ctcZ_22_25_r185_ok, ctcZ_22_25_r186_ok, ctcZ_22_25_r187_ok, ctcZ_22_25_r188_ok, ctcZ_22_25_r189_ok, ctcZ_22_25_r190_ok, ctcZ_22_25_r191_ok, ctcZ_22_25_r192_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c07 : List CRun := [ctcZ_22_25_r193, ctcZ_22_25_r194, ctcZ_22_25_r195, ctcZ_22_25_r196, ctcZ_22_25_r197, ctcZ_22_25_r198, ctcZ_22_25_r199, ctcZ_22_25_r200]

theorem ctcZ_22_25_c07_ok : (ctcZ_22_25_c07).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c07, List.all_cons, List.all_nil, ctcZ_22_25_r193_ok, ctcZ_22_25_r194_ok, ctcZ_22_25_r195_ok, ctcZ_22_25_r196_ok, ctcZ_22_25_r197_ok, ctcZ_22_25_r198_ok, ctcZ_22_25_r199_ok, ctcZ_22_25_r200_ok, Bool.and_self, Bool.and_true]

def ctcZ_22_25_c08 : List CRun := ctcZ_22_25_g001 ++ ctcZ_22_25_g002 ++ ctcZ_22_25_g003 ++ ctcZ_22_25_g004 ++ ctcZ_22_25_g005 ++ ctcZ_22_25_g006 ++ ctcZ_22_25_g007 ++ ctcZ_22_25_g008 ++ ctcZ_22_25_g009 ++ ctcZ_22_25_g010 ++ ctcZ_22_25_g011 ++ ctcZ_22_25_g012 ++ ctcZ_22_25_g013 ++ ctcZ_22_25_g014 ++ ctcZ_22_25_g015 ++ ctcZ_22_25_g016 ++ ctcZ_22_25_g017 ++ ctcZ_22_25_g018 ++ ctcZ_22_25_g019 ++ ctcZ_22_25_g020 ++ ctcZ_22_25_g021 ++ ctcZ_22_25_g022 ++ ctcZ_22_25_g023 ++ ctcZ_22_25_g024 ++ ctcZ_22_25_g025 ++ ctcZ_22_25_g026 ++ ctcZ_22_25_g027 ++ ctcZ_22_25_g028 ++ ctcZ_22_25_g029 ++ ctcZ_22_25_g030 ++ ctcZ_22_25_g031 ++ ctcZ_22_25_g032

theorem ctcZ_22_25_c08_ok : (ctcZ_22_25_c08).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c08, List.all_append, ctcZ_22_25_g001_ok, ctcZ_22_25_g002_ok, ctcZ_22_25_g003_ok, ctcZ_22_25_g004_ok, ctcZ_22_25_g005_ok, ctcZ_22_25_g006_ok, ctcZ_22_25_g007_ok, ctcZ_22_25_g008_ok, ctcZ_22_25_g009_ok, ctcZ_22_25_g010_ok, ctcZ_22_25_g011_ok, ctcZ_22_25_g012_ok, ctcZ_22_25_g013_ok, ctcZ_22_25_g014_ok, ctcZ_22_25_g015_ok, ctcZ_22_25_g016_ok, ctcZ_22_25_g017_ok, ctcZ_22_25_g018_ok, ctcZ_22_25_g019_ok, ctcZ_22_25_g020_ok, ctcZ_22_25_g021_ok, ctcZ_22_25_g022_ok, ctcZ_22_25_g023_ok, ctcZ_22_25_g024_ok, ctcZ_22_25_g025_ok, ctcZ_22_25_g026_ok, ctcZ_22_25_g027_ok, ctcZ_22_25_g028_ok, ctcZ_22_25_g029_ok, ctcZ_22_25_g030_ok, ctcZ_22_25_g031_ok, ctcZ_22_25_g032_ok, Bool.and_self]

def ctcZ_22_25_c09 : List CRun := ctcZ_22_25_g033 ++ ctcZ_22_25_g034 ++ ctcZ_22_25_g035 ++ ctcZ_22_25_g036 ++ ctcZ_22_25_g037 ++ ctcZ_22_25_g038 ++ ctcZ_22_25_g039 ++ ctcZ_22_25_g040 ++ ctcZ_22_25_g041 ++ ctcZ_22_25_g042 ++ ctcZ_22_25_g043 ++ ctcZ_22_25_g044 ++ ctcZ_22_25_g045 ++ ctcZ_22_25_g046 ++ ctcZ_22_25_g047 ++ ctcZ_22_25_g048 ++ ctcZ_22_25_g049 ++ ctcZ_22_25_g050 ++ ctcZ_22_25_g051 ++ ctcZ_22_25_g052 ++ ctcZ_22_25_g053 ++ ctcZ_22_25_g054 ++ ctcZ_22_25_g055 ++ ctcZ_22_25_g056 ++ ctcZ_22_25_g057 ++ ctcZ_22_25_g058 ++ ctcZ_22_25_g059 ++ ctcZ_22_25_g060 ++ ctcZ_22_25_g061 ++ ctcZ_22_25_g062 ++ ctcZ_22_25_g063 ++ ctcZ_22_25_g064

theorem ctcZ_22_25_c09_ok : (ctcZ_22_25_c09).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c09, List.all_append, ctcZ_22_25_g033_ok, ctcZ_22_25_g034_ok, ctcZ_22_25_g035_ok, ctcZ_22_25_g036_ok, ctcZ_22_25_g037_ok, ctcZ_22_25_g038_ok, ctcZ_22_25_g039_ok, ctcZ_22_25_g040_ok, ctcZ_22_25_g041_ok, ctcZ_22_25_g042_ok, ctcZ_22_25_g043_ok, ctcZ_22_25_g044_ok, ctcZ_22_25_g045_ok, ctcZ_22_25_g046_ok, ctcZ_22_25_g047_ok, ctcZ_22_25_g048_ok, ctcZ_22_25_g049_ok, ctcZ_22_25_g050_ok, ctcZ_22_25_g051_ok, ctcZ_22_25_g052_ok, ctcZ_22_25_g053_ok, ctcZ_22_25_g054_ok, ctcZ_22_25_g055_ok, ctcZ_22_25_g056_ok, ctcZ_22_25_g057_ok, ctcZ_22_25_g058_ok, ctcZ_22_25_g059_ok, ctcZ_22_25_g060_ok, ctcZ_22_25_g061_ok, ctcZ_22_25_g062_ok, ctcZ_22_25_g063_ok, ctcZ_22_25_g064_ok, Bool.and_self]

def ctcZ_22_25_c10 : List CRun := ctcZ_22_25_g065 ++ ctcZ_22_25_g066 ++ ctcZ_22_25_g067 ++ ctcZ_22_25_g068 ++ ctcZ_22_25_g069 ++ ctcZ_22_25_g070 ++ ctcZ_22_25_g071 ++ ctcZ_22_25_g072 ++ ctcZ_22_25_g073 ++ ctcZ_22_25_g074 ++ ctcZ_22_25_g075 ++ ctcZ_22_25_g076 ++ ctcZ_22_25_g077 ++ ctcZ_22_25_g078 ++ ctcZ_22_25_g079 ++ ctcZ_22_25_g080 ++ ctcZ_22_25_g081 ++ ctcZ_22_25_g082 ++ ctcZ_22_25_g083 ++ ctcZ_22_25_g084 ++ ctcZ_22_25_g085 ++ ctcZ_22_25_g086 ++ ctcZ_22_25_c01 ++ ctcZ_22_25_c02 ++ ctcZ_22_25_c03 ++ ctcZ_22_25_c04 ++ ctcZ_22_25_c05 ++ ctcZ_22_25_c06 ++ ctcZ_22_25_c07

theorem ctcZ_22_25_c10_ok : (ctcZ_22_25_c10).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25_c10, List.all_append, ctcZ_22_25_g065_ok, ctcZ_22_25_g066_ok, ctcZ_22_25_g067_ok, ctcZ_22_25_g068_ok, ctcZ_22_25_g069_ok, ctcZ_22_25_g070_ok, ctcZ_22_25_g071_ok, ctcZ_22_25_g072_ok, ctcZ_22_25_g073_ok, ctcZ_22_25_g074_ok, ctcZ_22_25_g075_ok, ctcZ_22_25_g076_ok, ctcZ_22_25_g077_ok, ctcZ_22_25_g078_ok, ctcZ_22_25_g079_ok, ctcZ_22_25_g080_ok, ctcZ_22_25_g081_ok, ctcZ_22_25_g082_ok, ctcZ_22_25_g083_ok, ctcZ_22_25_g084_ok, ctcZ_22_25_g085_ok, ctcZ_22_25_g086_ok, ctcZ_22_25_c01_ok, ctcZ_22_25_c02_ok, ctcZ_22_25_c03_ok, ctcZ_22_25_c04_ok, ctcZ_22_25_c05_ok, ctcZ_22_25_c06_ok, ctcZ_22_25_c07_ok, Bool.and_self]

def ctcZ_22_25 : List CRun := ctcZ_22_25_c08 ++ ctcZ_22_25_c09 ++ ctcZ_22_25_c10

theorem ctcZ_22_25_ok : (ctcZ_22_25).all (ctcRunChk 22 25) = true := by
  simp only [ctcZ_22_25, List.all_append, ctcZ_22_25_c08_ok, ctcZ_22_25_c09_ok, ctcZ_22_25_c10_ok, Bool.and_self]

theorem ctcZ_22_25_covD : ctcCoverD 22 25 7 ctcZ_22_25 = true := by decide +kernel

theorem ctcZ_22_25_s01 : ctcSCd 22 25 7 ctcZ_22_25 0 false 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s02 : ctcSCd 22 25 7 ctcZ_22_25 0 false 1 0 = true := by decide +kernel

theorem ctcZ_22_25_s03_t00 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s03_t01 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s03_t02 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s03_t03 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s03_t04 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s03_t05 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s03_t06 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s03_t07 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s03_t08 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s03_t09 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s03_t10 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s03_t11 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s03_t12 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s03_t13 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s03_t14 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s03_t15 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s03_t16 : ctcSQ 22 25 ctcZ_22_25 0 false 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s03 : ctcSCd 22 25 7 ctcZ_22_25 0 false 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s03_t00 (ctc_all_cons ctcZ_22_25_s03_t01 (ctc_all_cons ctcZ_22_25_s03_t02 (ctc_all_cons ctcZ_22_25_s03_t03 (ctc_all_cons ctcZ_22_25_s03_t04 (ctc_all_cons ctcZ_22_25_s03_t05 (ctc_all_cons ctcZ_22_25_s03_t06 (ctc_all_cons ctcZ_22_25_s03_t07 (ctc_all_cons ctcZ_22_25_s03_t08 (ctc_all_cons ctcZ_22_25_s03_t09 (ctc_all_cons ctcZ_22_25_s03_t10 (ctc_all_cons ctcZ_22_25_s03_t11 (ctc_all_cons ctcZ_22_25_s03_t12 (ctc_all_cons ctcZ_22_25_s03_t13 (ctc_all_cons ctcZ_22_25_s03_t14 (ctc_all_cons ctcZ_22_25_s03_t15 (ctc_all_cons ctcZ_22_25_s03_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s04 : ctcSEx 22 25 0 true 0 = true := by decide +kernel

theorem ctcZ_22_25_s05_t00 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s05_t01 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s05_t02 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s05_t03 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s05_t04 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s05_t05 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s05_t06 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s05_t07 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s05_t08 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s05_t09 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s05_t10 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s05_t11 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s05_t12 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s05_t13 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s05_t14 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s05_t15 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s05_t16 : ctcSQ 22 25 ctcZ_22_25 0 true 1 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s05 : ctcSCd 22 25 7 ctcZ_22_25 0 true 1 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s05_t00 (ctc_all_cons ctcZ_22_25_s05_t01 (ctc_all_cons ctcZ_22_25_s05_t02 (ctc_all_cons ctcZ_22_25_s05_t03 (ctc_all_cons ctcZ_22_25_s05_t04 (ctc_all_cons ctcZ_22_25_s05_t05 (ctc_all_cons ctcZ_22_25_s05_t06 (ctc_all_cons ctcZ_22_25_s05_t07 (ctc_all_cons ctcZ_22_25_s05_t08 (ctc_all_cons ctcZ_22_25_s05_t09 (ctc_all_cons ctcZ_22_25_s05_t10 (ctc_all_cons ctcZ_22_25_s05_t11 (ctc_all_cons ctcZ_22_25_s05_t12 (ctc_all_cons ctcZ_22_25_s05_t13 (ctc_all_cons ctcZ_22_25_s05_t14 (ctc_all_cons ctcZ_22_25_s05_t15 (ctc_all_cons ctcZ_22_25_s05_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s06_t00 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s06_t01 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s06_t02 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s06_t03 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s06_t04 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s06_t05 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s06_t06 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s06_t07 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s06_t08 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s06_t09 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s06_t10 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s06_t11 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s06_t12 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s06_t13 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s06_t14 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s06_t15 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s06_t16 : ctcSQ 22 25 ctcZ_22_25 0 true 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s06 : ctcSCd 22 25 7 ctcZ_22_25 0 true 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s06_t00 (ctc_all_cons ctcZ_22_25_s06_t01 (ctc_all_cons ctcZ_22_25_s06_t02 (ctc_all_cons ctcZ_22_25_s06_t03 (ctc_all_cons ctcZ_22_25_s06_t04 (ctc_all_cons ctcZ_22_25_s06_t05 (ctc_all_cons ctcZ_22_25_s06_t06 (ctc_all_cons ctcZ_22_25_s06_t07 (ctc_all_cons ctcZ_22_25_s06_t08 (ctc_all_cons ctcZ_22_25_s06_t09 (ctc_all_cons ctcZ_22_25_s06_t10 (ctc_all_cons ctcZ_22_25_s06_t11 (ctc_all_cons ctcZ_22_25_s06_t12 (ctc_all_cons ctcZ_22_25_s06_t13 (ctc_all_cons ctcZ_22_25_s06_t14 (ctc_all_cons ctcZ_22_25_s06_t15 (ctc_all_cons ctcZ_22_25_s06_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s07 : ctcSCd 22 25 7 ctcZ_22_25 1 false 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s08 : ctcSCd 22 25 7 ctcZ_22_25 1 false 1 0 = true := by decide +kernel

theorem ctcZ_22_25_s09_t00 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s09_t01 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s09_t02 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s09_t03 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s09_t04 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s09_t05 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s09_t06 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s09_t07 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s09_t08 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s09_t09 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s09_t10 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s09_t11 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s09_t12 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s09_t13 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s09_t14 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s09_t15 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s09_t16 : ctcSQ 22 25 ctcZ_22_25 1 false 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s09 : ctcSCd 22 25 7 ctcZ_22_25 1 false 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s09_t00 (ctc_all_cons ctcZ_22_25_s09_t01 (ctc_all_cons ctcZ_22_25_s09_t02 (ctc_all_cons ctcZ_22_25_s09_t03 (ctc_all_cons ctcZ_22_25_s09_t04 (ctc_all_cons ctcZ_22_25_s09_t05 (ctc_all_cons ctcZ_22_25_s09_t06 (ctc_all_cons ctcZ_22_25_s09_t07 (ctc_all_cons ctcZ_22_25_s09_t08 (ctc_all_cons ctcZ_22_25_s09_t09 (ctc_all_cons ctcZ_22_25_s09_t10 (ctc_all_cons ctcZ_22_25_s09_t11 (ctc_all_cons ctcZ_22_25_s09_t12 (ctc_all_cons ctcZ_22_25_s09_t13 (ctc_all_cons ctcZ_22_25_s09_t14 (ctc_all_cons ctcZ_22_25_s09_t15 (ctc_all_cons ctcZ_22_25_s09_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s10 : ctcSEx 22 25 1 true 0 = true := by decide +kernel

theorem ctcZ_22_25_s11_t00 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s11_t01 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s11_t02 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s11_t03 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s11_t04 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s11_t05 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s11_t06 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s11_t07 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s11_t08 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s11_t09 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s11_t10 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s11_t11 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s11_t12 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s11_t13 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s11_t14 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s11_t15 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s11_t16 : ctcSQ 22 25 ctcZ_22_25 1 true 1 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s11 : ctcSCd 22 25 7 ctcZ_22_25 1 true 1 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s11_t00 (ctc_all_cons ctcZ_22_25_s11_t01 (ctc_all_cons ctcZ_22_25_s11_t02 (ctc_all_cons ctcZ_22_25_s11_t03 (ctc_all_cons ctcZ_22_25_s11_t04 (ctc_all_cons ctcZ_22_25_s11_t05 (ctc_all_cons ctcZ_22_25_s11_t06 (ctc_all_cons ctcZ_22_25_s11_t07 (ctc_all_cons ctcZ_22_25_s11_t08 (ctc_all_cons ctcZ_22_25_s11_t09 (ctc_all_cons ctcZ_22_25_s11_t10 (ctc_all_cons ctcZ_22_25_s11_t11 (ctc_all_cons ctcZ_22_25_s11_t12 (ctc_all_cons ctcZ_22_25_s11_t13 (ctc_all_cons ctcZ_22_25_s11_t14 (ctc_all_cons ctcZ_22_25_s11_t15 (ctc_all_cons ctcZ_22_25_s11_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s12_t00 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s12_t01 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s12_t02 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s12_t03 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s12_t04 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s12_t05 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s12_t06 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s12_t07 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s12_t08 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s12_t09 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s12_t10 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s12_t11 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s12_t12 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s12_t13 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s12_t14 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s12_t15 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s12_t16 : ctcSQ 22 25 ctcZ_22_25 1 true 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s12 : ctcSCd 22 25 7 ctcZ_22_25 1 true 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s12_t00 (ctc_all_cons ctcZ_22_25_s12_t01 (ctc_all_cons ctcZ_22_25_s12_t02 (ctc_all_cons ctcZ_22_25_s12_t03 (ctc_all_cons ctcZ_22_25_s12_t04 (ctc_all_cons ctcZ_22_25_s12_t05 (ctc_all_cons ctcZ_22_25_s12_t06 (ctc_all_cons ctcZ_22_25_s12_t07 (ctc_all_cons ctcZ_22_25_s12_t08 (ctc_all_cons ctcZ_22_25_s12_t09 (ctc_all_cons ctcZ_22_25_s12_t10 (ctc_all_cons ctcZ_22_25_s12_t11 (ctc_all_cons ctcZ_22_25_s12_t12 (ctc_all_cons ctcZ_22_25_s12_t13 (ctc_all_cons ctcZ_22_25_s12_t14 (ctc_all_cons ctcZ_22_25_s12_t15 (ctc_all_cons ctcZ_22_25_s12_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s13 : ctcSCd 22 25 7 ctcZ_22_25 2 false 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s14 : ctcSCd 22 25 7 ctcZ_22_25 2 false 1 0 = true := by decide +kernel

theorem ctcZ_22_25_s15_t00 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s15_t01 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s15_t02 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s15_t03 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s15_t04 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s15_t05 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s15_t06 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s15_t07 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s15_t08 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s15_t09 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s15_t10 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s15_t11 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s15_t12 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s15_t13 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s15_t14 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s15_t15 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s15_t16 : ctcSQ 22 25 ctcZ_22_25 2 false 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s15 : ctcSCd 22 25 7 ctcZ_22_25 2 false 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s15_t00 (ctc_all_cons ctcZ_22_25_s15_t01 (ctc_all_cons ctcZ_22_25_s15_t02 (ctc_all_cons ctcZ_22_25_s15_t03 (ctc_all_cons ctcZ_22_25_s15_t04 (ctc_all_cons ctcZ_22_25_s15_t05 (ctc_all_cons ctcZ_22_25_s15_t06 (ctc_all_cons ctcZ_22_25_s15_t07 (ctc_all_cons ctcZ_22_25_s15_t08 (ctc_all_cons ctcZ_22_25_s15_t09 (ctc_all_cons ctcZ_22_25_s15_t10 (ctc_all_cons ctcZ_22_25_s15_t11 (ctc_all_cons ctcZ_22_25_s15_t12 (ctc_all_cons ctcZ_22_25_s15_t13 (ctc_all_cons ctcZ_22_25_s15_t14 (ctc_all_cons ctcZ_22_25_s15_t15 (ctc_all_cons ctcZ_22_25_s15_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s16 : ctcSEx 22 25 2 true 0 = true := by decide +kernel

theorem ctcZ_22_25_s17_t00 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s17_t01 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s17_t02 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s17_t03 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s17_t04 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s17_t05 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s17_t06 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s17_t07 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s17_t08 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s17_t09 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s17_t10 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s17_t11 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s17_t12 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s17_t13 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s17_t14 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s17_t15 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s17_t16 : ctcSQ 22 25 ctcZ_22_25 2 true 1 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s17 : ctcSCd 22 25 7 ctcZ_22_25 2 true 1 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s17_t00 (ctc_all_cons ctcZ_22_25_s17_t01 (ctc_all_cons ctcZ_22_25_s17_t02 (ctc_all_cons ctcZ_22_25_s17_t03 (ctc_all_cons ctcZ_22_25_s17_t04 (ctc_all_cons ctcZ_22_25_s17_t05 (ctc_all_cons ctcZ_22_25_s17_t06 (ctc_all_cons ctcZ_22_25_s17_t07 (ctc_all_cons ctcZ_22_25_s17_t08 (ctc_all_cons ctcZ_22_25_s17_t09 (ctc_all_cons ctcZ_22_25_s17_t10 (ctc_all_cons ctcZ_22_25_s17_t11 (ctc_all_cons ctcZ_22_25_s17_t12 (ctc_all_cons ctcZ_22_25_s17_t13 (ctc_all_cons ctcZ_22_25_s17_t14 (ctc_all_cons ctcZ_22_25_s17_t15 (ctc_all_cons ctcZ_22_25_s17_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s18_t00 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s18_t01 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s18_t02 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s18_t03 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s18_t04 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s18_t05 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s18_t06 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s18_t07 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s18_t08 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s18_t09 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s18_t10 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s18_t11 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s18_t12 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s18_t13 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s18_t14 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s18_t15 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s18_t16 : ctcSQ 22 25 ctcZ_22_25 2 true 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s18 : ctcSCd 22 25 7 ctcZ_22_25 2 true 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s18_t00 (ctc_all_cons ctcZ_22_25_s18_t01 (ctc_all_cons ctcZ_22_25_s18_t02 (ctc_all_cons ctcZ_22_25_s18_t03 (ctc_all_cons ctcZ_22_25_s18_t04 (ctc_all_cons ctcZ_22_25_s18_t05 (ctc_all_cons ctcZ_22_25_s18_t06 (ctc_all_cons ctcZ_22_25_s18_t07 (ctc_all_cons ctcZ_22_25_s18_t08 (ctc_all_cons ctcZ_22_25_s18_t09 (ctc_all_cons ctcZ_22_25_s18_t10 (ctc_all_cons ctcZ_22_25_s18_t11 (ctc_all_cons ctcZ_22_25_s18_t12 (ctc_all_cons ctcZ_22_25_s18_t13 (ctc_all_cons ctcZ_22_25_s18_t14 (ctc_all_cons ctcZ_22_25_s18_t15 (ctc_all_cons ctcZ_22_25_s18_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s19 : ctcSCd 22 25 7 ctcZ_22_25 3 false 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s20 : ctcSCd 22 25 7 ctcZ_22_25 3 false 1 0 = true := by decide +kernel

theorem ctcZ_22_25_s21_t00 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s21_t01 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s21_t02 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s21_t03 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s21_t04 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s21_t05 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s21_t06 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s21_t07 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s21_t08 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s21_t09 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s21_t10 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s21_t11 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s21_t12 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s21_t13 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s21_t14 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s21_t15 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s21_t16 : ctcSQ 22 25 ctcZ_22_25 3 false 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s21 : ctcSCd 22 25 7 ctcZ_22_25 3 false 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s21_t00 (ctc_all_cons ctcZ_22_25_s21_t01 (ctc_all_cons ctcZ_22_25_s21_t02 (ctc_all_cons ctcZ_22_25_s21_t03 (ctc_all_cons ctcZ_22_25_s21_t04 (ctc_all_cons ctcZ_22_25_s21_t05 (ctc_all_cons ctcZ_22_25_s21_t06 (ctc_all_cons ctcZ_22_25_s21_t07 (ctc_all_cons ctcZ_22_25_s21_t08 (ctc_all_cons ctcZ_22_25_s21_t09 (ctc_all_cons ctcZ_22_25_s21_t10 (ctc_all_cons ctcZ_22_25_s21_t11 (ctc_all_cons ctcZ_22_25_s21_t12 (ctc_all_cons ctcZ_22_25_s21_t13 (ctc_all_cons ctcZ_22_25_s21_t14 (ctc_all_cons ctcZ_22_25_s21_t15 (ctc_all_cons ctcZ_22_25_s21_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s22 : ctcSEx 22 25 3 true 0 = true := by decide +kernel

theorem ctcZ_22_25_s23_t00 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s23_t01 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s23_t02 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s23_t03 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s23_t04 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s23_t05 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s23_t06 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s23_t07 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s23_t08 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s23_t09 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s23_t10 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s23_t11 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s23_t12 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s23_t13 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s23_t14 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s23_t15 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s23_t16 : ctcSQ 22 25 ctcZ_22_25 3 true 1 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s23 : ctcSCd 22 25 7 ctcZ_22_25 3 true 1 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s23_t00 (ctc_all_cons ctcZ_22_25_s23_t01 (ctc_all_cons ctcZ_22_25_s23_t02 (ctc_all_cons ctcZ_22_25_s23_t03 (ctc_all_cons ctcZ_22_25_s23_t04 (ctc_all_cons ctcZ_22_25_s23_t05 (ctc_all_cons ctcZ_22_25_s23_t06 (ctc_all_cons ctcZ_22_25_s23_t07 (ctc_all_cons ctcZ_22_25_s23_t08 (ctc_all_cons ctcZ_22_25_s23_t09 (ctc_all_cons ctcZ_22_25_s23_t10 (ctc_all_cons ctcZ_22_25_s23_t11 (ctc_all_cons ctcZ_22_25_s23_t12 (ctc_all_cons ctcZ_22_25_s23_t13 (ctc_all_cons ctcZ_22_25_s23_t14 (ctc_all_cons ctcZ_22_25_s23_t15 (ctc_all_cons ctcZ_22_25_s23_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_s24_t00 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 0 = true := by decide +kernel

theorem ctcZ_22_25_s24_t01 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 1 = true := by decide +kernel

theorem ctcZ_22_25_s24_t02 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 2 = true := by decide +kernel

theorem ctcZ_22_25_s24_t03 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 3 = true := by decide +kernel

theorem ctcZ_22_25_s24_t04 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 4 = true := by decide +kernel

theorem ctcZ_22_25_s24_t05 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 5 = true := by decide +kernel

theorem ctcZ_22_25_s24_t06 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 6 = true := by decide +kernel

theorem ctcZ_22_25_s24_t07 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 7 = true := by decide +kernel

theorem ctcZ_22_25_s24_t08 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 8 = true := by decide +kernel

theorem ctcZ_22_25_s24_t09 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 9 = true := by decide +kernel

theorem ctcZ_22_25_s24_t10 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 10 = true := by decide +kernel

theorem ctcZ_22_25_s24_t11 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 11 = true := by decide +kernel

theorem ctcZ_22_25_s24_t12 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 12 = true := by decide +kernel

theorem ctcZ_22_25_s24_t13 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 13 = true := by decide +kernel

theorem ctcZ_22_25_s24_t14 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 14 = true := by decide +kernel

theorem ctcZ_22_25_s24_t15 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 15 = true := by decide +kernel

theorem ctcZ_22_25_s24_t16 : ctcSQ 22 25 ctcZ_22_25 3 true 2 0 16 = true := by decide +kernel

theorem ctcZ_22_25_s24 : ctcSCd 22 25 7 ctcZ_22_25 3 true 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] (by decide +kernel)
      (ctc_all_cons ctcZ_22_25_s24_t00 (ctc_all_cons ctcZ_22_25_s24_t01 (ctc_all_cons ctcZ_22_25_s24_t02 (ctc_all_cons ctcZ_22_25_s24_t03 (ctc_all_cons ctcZ_22_25_s24_t04 (ctc_all_cons ctcZ_22_25_s24_t05 (ctc_all_cons ctcZ_22_25_s24_t06 (ctc_all_cons ctcZ_22_25_s24_t07 (ctc_all_cons ctcZ_22_25_s24_t08 (ctc_all_cons ctcZ_22_25_s24_t09 (ctc_all_cons ctcZ_22_25_s24_t10 (ctc_all_cons ctcZ_22_25_s24_t11 (ctc_all_cons ctcZ_22_25_s24_t12 (ctc_all_cons ctcZ_22_25_s24_t13 (ctc_all_cons ctcZ_22_25_s24_t14 (ctc_all_cons ctcZ_22_25_s24_t15 (ctc_all_cons ctcZ_22_25_s24_t16 ctc_all_nil))))))))))))))))))

theorem ctcZ_22_25_covS : ctcCoverS 22 25 7 ctcZ_22_25 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, true, 0), (0, true, 1), (0, true, 2), (1, false, 0), (1, false, 1), (1, false, 2), (1, true, 0), (1, true, 1), (1, true, 2), (2, false, 0), (2, false, 1), (2, false, 2), (2, true, 0), (2, true, 1), (2, true, 2), (3, false, 0), (3, false, 1), (3, false, 2), (3, true, 0), (3, true, 1), (3, true, 2)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s03)
    (ctc_all_cons (ctcSC_of_ex ctcZ_22_25_s04)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s06)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s08)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s09)
    (ctc_all_cons (ctcSC_of_ex ctcZ_22_25_s10)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s11)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s12)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s15)
    (ctc_all_cons (ctcSC_of_ex ctcZ_22_25_s16)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s17)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s18)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s19)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s20)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s21)
    (ctc_all_cons (ctcSC_of_ex ctcZ_22_25_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_22_25_s24)
    ctc_all_nil))))))))))))))))))))))))

theorem ctcZ_22_25_dat : ctcPairData 22 25 = true := by decide +kernel

/-- **The pair (22,25)** for every face length. -/
theorem ctc_pairZ_22_25 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 22 25 :=
  ctc_pairOK_of_runs H Lmin 22 25 7 ctcZ_22_25 ctcZ_22_25_ok ctcZ_22_25_covD ctcZ_22_25_covS ctcZ_22_25_dat (by decide) (by decide)

#print axioms ctc_pairZ_22_25

end Erdos64.Planar.HK.S3.Tree
