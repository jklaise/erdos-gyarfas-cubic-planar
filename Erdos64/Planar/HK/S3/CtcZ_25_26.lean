/-
Erdős Problem 64 for cubic planar graphs: the pair (25,26) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_splitgen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_25_26_p01
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p02
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p03
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p04
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p05
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p06
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p07
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p08
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p09
public import Erdos64.Planar.HK.S3.CtcZ_25_26_p10
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x01
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x02
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x03
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x04
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x05
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x06
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x07
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x08
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x09
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x10
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x11
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x12
public import Erdos64.Planar.HK.S3.CtcZ_25_26_x13
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_25_26_c01 : List CRun := [ctcZ_25_26_r001, ctcZ_25_26_r002, ctcZ_25_26_r003, ctcZ_25_26_r004, ctcZ_25_26_r005, ctcZ_25_26_r006, ctcZ_25_26_r007, ctcZ_25_26_r008, ctcZ_25_26_r009, ctcZ_25_26_r010, ctcZ_25_26_r011, ctcZ_25_26_r012, ctcZ_25_26_r013, ctcZ_25_26_r014, ctcZ_25_26_r015, ctcZ_25_26_r016, ctcZ_25_26_r017, ctcZ_25_26_r018, ctcZ_25_26_r019, ctcZ_25_26_r020, ctcZ_25_26_r021, ctcZ_25_26_r022, ctcZ_25_26_r023, ctcZ_25_26_r024, ctcZ_25_26_r025, ctcZ_25_26_r026, ctcZ_25_26_r027, ctcZ_25_26_r028, ctcZ_25_26_r029, ctcZ_25_26_r030, ctcZ_25_26_r031, ctcZ_25_26_r032]

theorem ctcZ_25_26_c01_ok : (ctcZ_25_26_c01).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c01, List.all_cons, List.all_nil, ctcZ_25_26_r001_ok, ctcZ_25_26_r002_ok, ctcZ_25_26_r003_ok, ctcZ_25_26_r004_ok, ctcZ_25_26_r005_ok, ctcZ_25_26_r006_ok, ctcZ_25_26_r007_ok, ctcZ_25_26_r008_ok, ctcZ_25_26_r009_ok, ctcZ_25_26_r010_ok, ctcZ_25_26_r011_ok, ctcZ_25_26_r012_ok, ctcZ_25_26_r013_ok, ctcZ_25_26_r014_ok, ctcZ_25_26_r015_ok, ctcZ_25_26_r016_ok, ctcZ_25_26_r017_ok, ctcZ_25_26_r018_ok, ctcZ_25_26_r019_ok, ctcZ_25_26_r020_ok, ctcZ_25_26_r021_ok, ctcZ_25_26_r022_ok, ctcZ_25_26_r023_ok, ctcZ_25_26_r024_ok, ctcZ_25_26_r025_ok, ctcZ_25_26_r026_ok, ctcZ_25_26_r027_ok, ctcZ_25_26_r028_ok, ctcZ_25_26_r029_ok, ctcZ_25_26_r030_ok, ctcZ_25_26_r031_ok, ctcZ_25_26_r032_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c02 : List CRun := [ctcZ_25_26_r033, ctcZ_25_26_r034, ctcZ_25_26_r035, ctcZ_25_26_r036, ctcZ_25_26_r037, ctcZ_25_26_r038, ctcZ_25_26_r039, ctcZ_25_26_r040, ctcZ_25_26_r041, ctcZ_25_26_r042, ctcZ_25_26_r043, ctcZ_25_26_r044, ctcZ_25_26_r045, ctcZ_25_26_r046, ctcZ_25_26_r047, ctcZ_25_26_r048, ctcZ_25_26_r049, ctcZ_25_26_r050, ctcZ_25_26_r051, ctcZ_25_26_r052, ctcZ_25_26_r053, ctcZ_25_26_r054, ctcZ_25_26_r055, ctcZ_25_26_r056, ctcZ_25_26_r057, ctcZ_25_26_r058, ctcZ_25_26_r059, ctcZ_25_26_r060, ctcZ_25_26_r061, ctcZ_25_26_r062, ctcZ_25_26_r063, ctcZ_25_26_r064]

theorem ctcZ_25_26_c02_ok : (ctcZ_25_26_c02).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c02, List.all_cons, List.all_nil, ctcZ_25_26_r033_ok, ctcZ_25_26_r034_ok, ctcZ_25_26_r035_ok, ctcZ_25_26_r036_ok, ctcZ_25_26_r037_ok, ctcZ_25_26_r038_ok, ctcZ_25_26_r039_ok, ctcZ_25_26_r040_ok, ctcZ_25_26_r041_ok, ctcZ_25_26_r042_ok, ctcZ_25_26_r043_ok, ctcZ_25_26_r044_ok, ctcZ_25_26_r045_ok, ctcZ_25_26_r046_ok, ctcZ_25_26_r047_ok, ctcZ_25_26_r048_ok, ctcZ_25_26_r049_ok, ctcZ_25_26_r050_ok, ctcZ_25_26_r051_ok, ctcZ_25_26_r052_ok, ctcZ_25_26_r053_ok, ctcZ_25_26_r054_ok, ctcZ_25_26_r055_ok, ctcZ_25_26_r056_ok, ctcZ_25_26_r057_ok, ctcZ_25_26_r058_ok, ctcZ_25_26_r059_ok, ctcZ_25_26_r060_ok, ctcZ_25_26_r061_ok, ctcZ_25_26_r062_ok, ctcZ_25_26_r063_ok, ctcZ_25_26_r064_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c03 : List CRun := [ctcZ_25_26_r065, ctcZ_25_26_r066, ctcZ_25_26_r067, ctcZ_25_26_r068, ctcZ_25_26_r069, ctcZ_25_26_r070, ctcZ_25_26_r071, ctcZ_25_26_r072, ctcZ_25_26_r073, ctcZ_25_26_r074, ctcZ_25_26_r075, ctcZ_25_26_r076, ctcZ_25_26_r077, ctcZ_25_26_r078, ctcZ_25_26_r079, ctcZ_25_26_r080, ctcZ_25_26_r081, ctcZ_25_26_r082, ctcZ_25_26_r083, ctcZ_25_26_r084, ctcZ_25_26_r085, ctcZ_25_26_r086, ctcZ_25_26_r087, ctcZ_25_26_r088, ctcZ_25_26_r089, ctcZ_25_26_r090, ctcZ_25_26_r091, ctcZ_25_26_r092, ctcZ_25_26_r093, ctcZ_25_26_r094, ctcZ_25_26_r095, ctcZ_25_26_r096]

theorem ctcZ_25_26_c03_ok : (ctcZ_25_26_c03).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c03, List.all_cons, List.all_nil, ctcZ_25_26_r065_ok, ctcZ_25_26_r066_ok, ctcZ_25_26_r067_ok, ctcZ_25_26_r068_ok, ctcZ_25_26_r069_ok, ctcZ_25_26_r070_ok, ctcZ_25_26_r071_ok, ctcZ_25_26_r072_ok, ctcZ_25_26_r073_ok, ctcZ_25_26_r074_ok, ctcZ_25_26_r075_ok, ctcZ_25_26_r076_ok, ctcZ_25_26_r077_ok, ctcZ_25_26_r078_ok, ctcZ_25_26_r079_ok, ctcZ_25_26_r080_ok, ctcZ_25_26_r081_ok, ctcZ_25_26_r082_ok, ctcZ_25_26_r083_ok, ctcZ_25_26_r084_ok, ctcZ_25_26_r085_ok, ctcZ_25_26_r086_ok, ctcZ_25_26_r087_ok, ctcZ_25_26_r088_ok, ctcZ_25_26_r089_ok, ctcZ_25_26_r090_ok, ctcZ_25_26_r091_ok, ctcZ_25_26_r092_ok, ctcZ_25_26_r093_ok, ctcZ_25_26_r094_ok, ctcZ_25_26_r095_ok, ctcZ_25_26_r096_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c04 : List CRun := [ctcZ_25_26_r097, ctcZ_25_26_r098, ctcZ_25_26_r099, ctcZ_25_26_r100, ctcZ_25_26_r101, ctcZ_25_26_r102, ctcZ_25_26_r103, ctcZ_25_26_r104, ctcZ_25_26_r105, ctcZ_25_26_r106, ctcZ_25_26_r107, ctcZ_25_26_r108, ctcZ_25_26_r109, ctcZ_25_26_r110, ctcZ_25_26_r111, ctcZ_25_26_r112, ctcZ_25_26_r113, ctcZ_25_26_r114, ctcZ_25_26_r115, ctcZ_25_26_r116, ctcZ_25_26_r117, ctcZ_25_26_r118, ctcZ_25_26_r119, ctcZ_25_26_r120, ctcZ_25_26_r121, ctcZ_25_26_r122, ctcZ_25_26_r123, ctcZ_25_26_r124, ctcZ_25_26_r125, ctcZ_25_26_r126, ctcZ_25_26_r127, ctcZ_25_26_r128]

theorem ctcZ_25_26_c04_ok : (ctcZ_25_26_c04).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c04, List.all_cons, List.all_nil, ctcZ_25_26_r097_ok, ctcZ_25_26_r098_ok, ctcZ_25_26_r099_ok, ctcZ_25_26_r100_ok, ctcZ_25_26_r101_ok, ctcZ_25_26_r102_ok, ctcZ_25_26_r103_ok, ctcZ_25_26_r104_ok, ctcZ_25_26_r105_ok, ctcZ_25_26_r106_ok, ctcZ_25_26_r107_ok, ctcZ_25_26_r108_ok, ctcZ_25_26_r109_ok, ctcZ_25_26_r110_ok, ctcZ_25_26_r111_ok, ctcZ_25_26_r112_ok, ctcZ_25_26_r113_ok, ctcZ_25_26_r114_ok, ctcZ_25_26_r115_ok, ctcZ_25_26_r116_ok, ctcZ_25_26_r117_ok, ctcZ_25_26_r118_ok, ctcZ_25_26_r119_ok, ctcZ_25_26_r120_ok, ctcZ_25_26_r121_ok, ctcZ_25_26_r122_ok, ctcZ_25_26_r123_ok, ctcZ_25_26_r124_ok, ctcZ_25_26_r125_ok, ctcZ_25_26_r126_ok, ctcZ_25_26_r127_ok, ctcZ_25_26_r128_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c05 : List CRun := [ctcZ_25_26_r129, ctcZ_25_26_r130, ctcZ_25_26_r131, ctcZ_25_26_r132, ctcZ_25_26_r133, ctcZ_25_26_r134, ctcZ_25_26_r135, ctcZ_25_26_r136, ctcZ_25_26_r137, ctcZ_25_26_r138, ctcZ_25_26_r139, ctcZ_25_26_r140, ctcZ_25_26_r141, ctcZ_25_26_r142, ctcZ_25_26_r143, ctcZ_25_26_r144, ctcZ_25_26_r145, ctcZ_25_26_r146, ctcZ_25_26_r147, ctcZ_25_26_r148, ctcZ_25_26_r149, ctcZ_25_26_r150, ctcZ_25_26_r151, ctcZ_25_26_r152, ctcZ_25_26_r153, ctcZ_25_26_r154, ctcZ_25_26_r155, ctcZ_25_26_r156, ctcZ_25_26_r157, ctcZ_25_26_r158, ctcZ_25_26_r159, ctcZ_25_26_r160]

theorem ctcZ_25_26_c05_ok : (ctcZ_25_26_c05).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c05, List.all_cons, List.all_nil, ctcZ_25_26_r129_ok, ctcZ_25_26_r130_ok, ctcZ_25_26_r131_ok, ctcZ_25_26_r132_ok, ctcZ_25_26_r133_ok, ctcZ_25_26_r134_ok, ctcZ_25_26_r135_ok, ctcZ_25_26_r136_ok, ctcZ_25_26_r137_ok, ctcZ_25_26_r138_ok, ctcZ_25_26_r139_ok, ctcZ_25_26_r140_ok, ctcZ_25_26_r141_ok, ctcZ_25_26_r142_ok, ctcZ_25_26_r143_ok, ctcZ_25_26_r144_ok, ctcZ_25_26_r145_ok, ctcZ_25_26_r146_ok, ctcZ_25_26_r147_ok, ctcZ_25_26_r148_ok, ctcZ_25_26_r149_ok, ctcZ_25_26_r150_ok, ctcZ_25_26_r151_ok, ctcZ_25_26_r152_ok, ctcZ_25_26_r153_ok, ctcZ_25_26_r154_ok, ctcZ_25_26_r155_ok, ctcZ_25_26_r156_ok, ctcZ_25_26_r157_ok, ctcZ_25_26_r158_ok, ctcZ_25_26_r159_ok, ctcZ_25_26_r160_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c06 : List CRun := [ctcZ_25_26_r161, ctcZ_25_26_r162, ctcZ_25_26_r163, ctcZ_25_26_r164, ctcZ_25_26_r165, ctcZ_25_26_r166, ctcZ_25_26_r167, ctcZ_25_26_r168, ctcZ_25_26_r169, ctcZ_25_26_r170, ctcZ_25_26_r171, ctcZ_25_26_r172, ctcZ_25_26_r173, ctcZ_25_26_r174, ctcZ_25_26_r175, ctcZ_25_26_r176, ctcZ_25_26_r177, ctcZ_25_26_r178, ctcZ_25_26_r179, ctcZ_25_26_r180, ctcZ_25_26_r181, ctcZ_25_26_r182, ctcZ_25_26_r183, ctcZ_25_26_r184, ctcZ_25_26_r185, ctcZ_25_26_r186, ctcZ_25_26_r187, ctcZ_25_26_r188, ctcZ_25_26_r189, ctcZ_25_26_r190, ctcZ_25_26_r191, ctcZ_25_26_r192]

theorem ctcZ_25_26_c06_ok : (ctcZ_25_26_c06).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c06, List.all_cons, List.all_nil, ctcZ_25_26_r161_ok, ctcZ_25_26_r162_ok, ctcZ_25_26_r163_ok, ctcZ_25_26_r164_ok, ctcZ_25_26_r165_ok, ctcZ_25_26_r166_ok, ctcZ_25_26_r167_ok, ctcZ_25_26_r168_ok, ctcZ_25_26_r169_ok, ctcZ_25_26_r170_ok, ctcZ_25_26_r171_ok, ctcZ_25_26_r172_ok, ctcZ_25_26_r173_ok, ctcZ_25_26_r174_ok, ctcZ_25_26_r175_ok, ctcZ_25_26_r176_ok, ctcZ_25_26_r177_ok, ctcZ_25_26_r178_ok, ctcZ_25_26_r179_ok, ctcZ_25_26_r180_ok, ctcZ_25_26_r181_ok, ctcZ_25_26_r182_ok, ctcZ_25_26_r183_ok, ctcZ_25_26_r184_ok, ctcZ_25_26_r185_ok, ctcZ_25_26_r186_ok, ctcZ_25_26_r187_ok, ctcZ_25_26_r188_ok, ctcZ_25_26_r189_ok, ctcZ_25_26_r190_ok, ctcZ_25_26_r191_ok, ctcZ_25_26_r192_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c07 : List CRun := [ctcZ_25_26_r193, ctcZ_25_26_r194, ctcZ_25_26_r195, ctcZ_25_26_r196, ctcZ_25_26_r197, ctcZ_25_26_r198, ctcZ_25_26_r199, ctcZ_25_26_r200, ctcZ_25_26_r201, ctcZ_25_26_r202, ctcZ_25_26_r203, ctcZ_25_26_r204, ctcZ_25_26_r205, ctcZ_25_26_r206, ctcZ_25_26_r207, ctcZ_25_26_r208, ctcZ_25_26_r209, ctcZ_25_26_r210, ctcZ_25_26_r211, ctcZ_25_26_r212, ctcZ_25_26_r213, ctcZ_25_26_r214, ctcZ_25_26_r215, ctcZ_25_26_r216, ctcZ_25_26_r217, ctcZ_25_26_r218, ctcZ_25_26_r219, ctcZ_25_26_r220, ctcZ_25_26_r221, ctcZ_25_26_r222, ctcZ_25_26_r223, ctcZ_25_26_r224]

theorem ctcZ_25_26_c07_ok : (ctcZ_25_26_c07).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c07, List.all_cons, List.all_nil, ctcZ_25_26_r193_ok, ctcZ_25_26_r194_ok, ctcZ_25_26_r195_ok, ctcZ_25_26_r196_ok, ctcZ_25_26_r197_ok, ctcZ_25_26_r198_ok, ctcZ_25_26_r199_ok, ctcZ_25_26_r200_ok, ctcZ_25_26_r201_ok, ctcZ_25_26_r202_ok, ctcZ_25_26_r203_ok, ctcZ_25_26_r204_ok, ctcZ_25_26_r205_ok, ctcZ_25_26_r206_ok, ctcZ_25_26_r207_ok, ctcZ_25_26_r208_ok, ctcZ_25_26_r209_ok, ctcZ_25_26_r210_ok, ctcZ_25_26_r211_ok, ctcZ_25_26_r212_ok, ctcZ_25_26_r213_ok, ctcZ_25_26_r214_ok, ctcZ_25_26_r215_ok, ctcZ_25_26_r216_ok, ctcZ_25_26_r217_ok, ctcZ_25_26_r218_ok, ctcZ_25_26_r219_ok, ctcZ_25_26_r220_ok, ctcZ_25_26_r221_ok, ctcZ_25_26_r222_ok, ctcZ_25_26_r223_ok, ctcZ_25_26_r224_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c08 : List CRun := [ctcZ_25_26_r225, ctcZ_25_26_r226, ctcZ_25_26_r227, ctcZ_25_26_r228, ctcZ_25_26_r229, ctcZ_25_26_r230, ctcZ_25_26_r231, ctcZ_25_26_r232, ctcZ_25_26_r233, ctcZ_25_26_r234, ctcZ_25_26_r235, ctcZ_25_26_r236, ctcZ_25_26_r237, ctcZ_25_26_r238, ctcZ_25_26_r239, ctcZ_25_26_r240, ctcZ_25_26_r241, ctcZ_25_26_r242, ctcZ_25_26_r243, ctcZ_25_26_r244, ctcZ_25_26_r245, ctcZ_25_26_r246, ctcZ_25_26_r247, ctcZ_25_26_r248, ctcZ_25_26_r249, ctcZ_25_26_r250, ctcZ_25_26_r251, ctcZ_25_26_r252, ctcZ_25_26_r253, ctcZ_25_26_r254, ctcZ_25_26_r255, ctcZ_25_26_r256]

theorem ctcZ_25_26_c08_ok : (ctcZ_25_26_c08).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c08, List.all_cons, List.all_nil, ctcZ_25_26_r225_ok, ctcZ_25_26_r226_ok, ctcZ_25_26_r227_ok, ctcZ_25_26_r228_ok, ctcZ_25_26_r229_ok, ctcZ_25_26_r230_ok, ctcZ_25_26_r231_ok, ctcZ_25_26_r232_ok, ctcZ_25_26_r233_ok, ctcZ_25_26_r234_ok, ctcZ_25_26_r235_ok, ctcZ_25_26_r236_ok, ctcZ_25_26_r237_ok, ctcZ_25_26_r238_ok, ctcZ_25_26_r239_ok, ctcZ_25_26_r240_ok, ctcZ_25_26_r241_ok, ctcZ_25_26_r242_ok, ctcZ_25_26_r243_ok, ctcZ_25_26_r244_ok, ctcZ_25_26_r245_ok, ctcZ_25_26_r246_ok, ctcZ_25_26_r247_ok, ctcZ_25_26_r248_ok, ctcZ_25_26_r249_ok, ctcZ_25_26_r250_ok, ctcZ_25_26_r251_ok, ctcZ_25_26_r252_ok, ctcZ_25_26_r253_ok, ctcZ_25_26_r254_ok, ctcZ_25_26_r255_ok, ctcZ_25_26_r256_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c09 : List CRun := [ctcZ_25_26_r257, ctcZ_25_26_r258, ctcZ_25_26_r259, ctcZ_25_26_r260, ctcZ_25_26_r261, ctcZ_25_26_r262, ctcZ_25_26_r263, ctcZ_25_26_r264, ctcZ_25_26_r265, ctcZ_25_26_r266, ctcZ_25_26_r267, ctcZ_25_26_r268, ctcZ_25_26_r269, ctcZ_25_26_r270, ctcZ_25_26_r271, ctcZ_25_26_r272, ctcZ_25_26_r273, ctcZ_25_26_r274, ctcZ_25_26_r275, ctcZ_25_26_r276, ctcZ_25_26_r277, ctcZ_25_26_r278, ctcZ_25_26_r279, ctcZ_25_26_r280, ctcZ_25_26_r281, ctcZ_25_26_r282, ctcZ_25_26_r283, ctcZ_25_26_r284, ctcZ_25_26_r285, ctcZ_25_26_r286, ctcZ_25_26_r287, ctcZ_25_26_r288]

theorem ctcZ_25_26_c09_ok : (ctcZ_25_26_c09).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c09, List.all_cons, List.all_nil, ctcZ_25_26_r257_ok, ctcZ_25_26_r258_ok, ctcZ_25_26_r259_ok, ctcZ_25_26_r260_ok, ctcZ_25_26_r261_ok, ctcZ_25_26_r262_ok, ctcZ_25_26_r263_ok, ctcZ_25_26_r264_ok, ctcZ_25_26_r265_ok, ctcZ_25_26_r266_ok, ctcZ_25_26_r267_ok, ctcZ_25_26_r268_ok, ctcZ_25_26_r269_ok, ctcZ_25_26_r270_ok, ctcZ_25_26_r271_ok, ctcZ_25_26_r272_ok, ctcZ_25_26_r273_ok, ctcZ_25_26_r274_ok, ctcZ_25_26_r275_ok, ctcZ_25_26_r276_ok, ctcZ_25_26_r277_ok, ctcZ_25_26_r278_ok, ctcZ_25_26_r279_ok, ctcZ_25_26_r280_ok, ctcZ_25_26_r281_ok, ctcZ_25_26_r282_ok, ctcZ_25_26_r283_ok, ctcZ_25_26_r284_ok, ctcZ_25_26_r285_ok, ctcZ_25_26_r286_ok, ctcZ_25_26_r287_ok, ctcZ_25_26_r288_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c10 : List CRun := [ctcZ_25_26_r289, ctcZ_25_26_r290, ctcZ_25_26_r291, ctcZ_25_26_r292, ctcZ_25_26_r293]

theorem ctcZ_25_26_c10_ok : (ctcZ_25_26_c10).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c10, List.all_cons, List.all_nil, ctcZ_25_26_r289_ok, ctcZ_25_26_r290_ok, ctcZ_25_26_r291_ok, ctcZ_25_26_r292_ok, ctcZ_25_26_r293_ok, Bool.and_self, Bool.and_true]

def ctcZ_25_26_c11 : List CRun := ctcZ_25_26_g001 ++ ctcZ_25_26_g002 ++ ctcZ_25_26_g003 ++ ctcZ_25_26_g004 ++ ctcZ_25_26_g005 ++ ctcZ_25_26_g006 ++ ctcZ_25_26_g007 ++ ctcZ_25_26_g008 ++ ctcZ_25_26_g009 ++ ctcZ_25_26_g010 ++ ctcZ_25_26_g011 ++ ctcZ_25_26_g012 ++ ctcZ_25_26_g013 ++ ctcZ_25_26_g014 ++ ctcZ_25_26_g015 ++ ctcZ_25_26_g016 ++ ctcZ_25_26_g017 ++ ctcZ_25_26_g018 ++ ctcZ_25_26_g019 ++ ctcZ_25_26_g020 ++ ctcZ_25_26_g021 ++ ctcZ_25_26_g022 ++ ctcZ_25_26_g023 ++ ctcZ_25_26_g024 ++ ctcZ_25_26_g025 ++ ctcZ_25_26_g026 ++ ctcZ_25_26_g027 ++ ctcZ_25_26_g028 ++ ctcZ_25_26_g029 ++ ctcZ_25_26_g030 ++ ctcZ_25_26_g031 ++ ctcZ_25_26_g032

theorem ctcZ_25_26_c11_ok : (ctcZ_25_26_c11).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c11, List.all_append, ctcZ_25_26_g001_ok, ctcZ_25_26_g002_ok, ctcZ_25_26_g003_ok, ctcZ_25_26_g004_ok, ctcZ_25_26_g005_ok, ctcZ_25_26_g006_ok, ctcZ_25_26_g007_ok, ctcZ_25_26_g008_ok, ctcZ_25_26_g009_ok, ctcZ_25_26_g010_ok, ctcZ_25_26_g011_ok, ctcZ_25_26_g012_ok, ctcZ_25_26_g013_ok, ctcZ_25_26_g014_ok, ctcZ_25_26_g015_ok, ctcZ_25_26_g016_ok, ctcZ_25_26_g017_ok, ctcZ_25_26_g018_ok, ctcZ_25_26_g019_ok, ctcZ_25_26_g020_ok, ctcZ_25_26_g021_ok, ctcZ_25_26_g022_ok, ctcZ_25_26_g023_ok, ctcZ_25_26_g024_ok, ctcZ_25_26_g025_ok, ctcZ_25_26_g026_ok, ctcZ_25_26_g027_ok, ctcZ_25_26_g028_ok, ctcZ_25_26_g029_ok, ctcZ_25_26_g030_ok, ctcZ_25_26_g031_ok, ctcZ_25_26_g032_ok, Bool.and_self]

def ctcZ_25_26_c12 : List CRun := ctcZ_25_26_g033 ++ ctcZ_25_26_g034 ++ ctcZ_25_26_g035 ++ ctcZ_25_26_g036 ++ ctcZ_25_26_g037 ++ ctcZ_25_26_g038 ++ ctcZ_25_26_g039 ++ ctcZ_25_26_g040 ++ ctcZ_25_26_g041 ++ ctcZ_25_26_g042 ++ ctcZ_25_26_g043 ++ ctcZ_25_26_g044 ++ ctcZ_25_26_g045 ++ ctcZ_25_26_g046 ++ ctcZ_25_26_g047 ++ ctcZ_25_26_g048 ++ ctcZ_25_26_g049 ++ ctcZ_25_26_g050 ++ ctcZ_25_26_g051 ++ ctcZ_25_26_g052 ++ ctcZ_25_26_g053 ++ ctcZ_25_26_g054 ++ ctcZ_25_26_g055 ++ ctcZ_25_26_g056 ++ ctcZ_25_26_g057 ++ ctcZ_25_26_g058 ++ ctcZ_25_26_g059 ++ ctcZ_25_26_g060 ++ ctcZ_25_26_g061 ++ ctcZ_25_26_g062 ++ ctcZ_25_26_g063 ++ ctcZ_25_26_g064

theorem ctcZ_25_26_c12_ok : (ctcZ_25_26_c12).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c12, List.all_append, ctcZ_25_26_g033_ok, ctcZ_25_26_g034_ok, ctcZ_25_26_g035_ok, ctcZ_25_26_g036_ok, ctcZ_25_26_g037_ok, ctcZ_25_26_g038_ok, ctcZ_25_26_g039_ok, ctcZ_25_26_g040_ok, ctcZ_25_26_g041_ok, ctcZ_25_26_g042_ok, ctcZ_25_26_g043_ok, ctcZ_25_26_g044_ok, ctcZ_25_26_g045_ok, ctcZ_25_26_g046_ok, ctcZ_25_26_g047_ok, ctcZ_25_26_g048_ok, ctcZ_25_26_g049_ok, ctcZ_25_26_g050_ok, ctcZ_25_26_g051_ok, ctcZ_25_26_g052_ok, ctcZ_25_26_g053_ok, ctcZ_25_26_g054_ok, ctcZ_25_26_g055_ok, ctcZ_25_26_g056_ok, ctcZ_25_26_g057_ok, ctcZ_25_26_g058_ok, ctcZ_25_26_g059_ok, ctcZ_25_26_g060_ok, ctcZ_25_26_g061_ok, ctcZ_25_26_g062_ok, ctcZ_25_26_g063_ok, ctcZ_25_26_g064_ok, Bool.and_self]

def ctcZ_25_26_c13 : List CRun := ctcZ_25_26_g065 ++ ctcZ_25_26_g066 ++ ctcZ_25_26_g067 ++ ctcZ_25_26_g068 ++ ctcZ_25_26_g069 ++ ctcZ_25_26_g070 ++ ctcZ_25_26_g071 ++ ctcZ_25_26_g072 ++ ctcZ_25_26_g073 ++ ctcZ_25_26_g074 ++ ctcZ_25_26_g075 ++ ctcZ_25_26_g076 ++ ctcZ_25_26_g077 ++ ctcZ_25_26_g078 ++ ctcZ_25_26_g079 ++ ctcZ_25_26_g080 ++ ctcZ_25_26_g081 ++ ctcZ_25_26_g082 ++ ctcZ_25_26_g083 ++ ctcZ_25_26_g084 ++ ctcZ_25_26_g085 ++ ctcZ_25_26_g086 ++ ctcZ_25_26_g087 ++ ctcZ_25_26_g088 ++ ctcZ_25_26_c01 ++ ctcZ_25_26_c02 ++ ctcZ_25_26_c03 ++ ctcZ_25_26_c04 ++ ctcZ_25_26_c05 ++ ctcZ_25_26_c06 ++ ctcZ_25_26_c07 ++ ctcZ_25_26_c08

theorem ctcZ_25_26_c13_ok : (ctcZ_25_26_c13).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c13, List.all_append, ctcZ_25_26_g065_ok, ctcZ_25_26_g066_ok, ctcZ_25_26_g067_ok, ctcZ_25_26_g068_ok, ctcZ_25_26_g069_ok, ctcZ_25_26_g070_ok, ctcZ_25_26_g071_ok, ctcZ_25_26_g072_ok, ctcZ_25_26_g073_ok, ctcZ_25_26_g074_ok, ctcZ_25_26_g075_ok, ctcZ_25_26_g076_ok, ctcZ_25_26_g077_ok, ctcZ_25_26_g078_ok, ctcZ_25_26_g079_ok, ctcZ_25_26_g080_ok, ctcZ_25_26_g081_ok, ctcZ_25_26_g082_ok, ctcZ_25_26_g083_ok, ctcZ_25_26_g084_ok, ctcZ_25_26_g085_ok, ctcZ_25_26_g086_ok, ctcZ_25_26_g087_ok, ctcZ_25_26_g088_ok, ctcZ_25_26_c01_ok, ctcZ_25_26_c02_ok, ctcZ_25_26_c03_ok, ctcZ_25_26_c04_ok, ctcZ_25_26_c05_ok, ctcZ_25_26_c06_ok, ctcZ_25_26_c07_ok, ctcZ_25_26_c08_ok, Bool.and_self]

def ctcZ_25_26_c14 : List CRun := ctcZ_25_26_c09 ++ ctcZ_25_26_c10

theorem ctcZ_25_26_c14_ok : (ctcZ_25_26_c14).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26_c14, List.all_append, ctcZ_25_26_c09_ok, ctcZ_25_26_c10_ok, Bool.and_self]

def ctcZ_25_26 : List CRun := ctcZ_25_26_c11 ++ ctcZ_25_26_c12 ++ ctcZ_25_26_c13 ++ ctcZ_25_26_c14

theorem ctcZ_25_26_ok : (ctcZ_25_26).all (ctcRunChk 25 26) = true := by
  simp only [ctcZ_25_26, List.all_append, ctcZ_25_26_c11_ok, ctcZ_25_26_c12_ok, ctcZ_25_26_c13_ok, ctcZ_25_26_c14_ok, Bool.and_self]

theorem ctcZ_25_26_covD : ctcCoverD 25 26 8 ctcZ_25_26 = true := by decide +kernel

theorem ctcZ_25_26_s01 : ctcSCd 25 26 8 ctcZ_25_26 0 false 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s02 : ctcSCd 25 26 8 ctcZ_25_26 0 false 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s03 : ctcSCd 25 26 8 ctcZ_25_26 0 false 2 0 = true := by decide +kernel

theorem ctcZ_25_26_s04 : ctcSEx 25 26 0 true 0 = true := by decide +kernel

theorem ctcZ_25_26_s05 : ctcSCd 25 26 8 ctcZ_25_26 0 true 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s06 : ctcSCd 25 26 8 ctcZ_25_26 0 true 2 0 = true := by decide +kernel

theorem ctcZ_25_26_s07 : ctcSCd 25 26 8 ctcZ_25_26 0 true 3 0 = true := by decide +kernel

theorem ctcZ_25_26_s08 : ctcSCd 25 26 8 ctcZ_25_26 1 false 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s09 : ctcSCd 25 26 8 ctcZ_25_26 1 false 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s10 : ctcSCd 25 26 8 ctcZ_25_26 1 false 2 0 = true := by decide +kernel

theorem ctcZ_25_26_s11 : ctcSEx 25 26 1 true 0 = true := by decide +kernel

theorem ctcZ_25_26_s12 : ctcSCd 25 26 8 ctcZ_25_26 1 true 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s13 : ctcSCd 25 26 8 ctcZ_25_26 1 true 2 0 = true := by decide +kernel

theorem ctcZ_25_26_s14 : ctcSCd 25 26 8 ctcZ_25_26 1 true 3 0 = true := by decide +kernel

theorem ctcZ_25_26_s15 : ctcSCd 25 26 8 ctcZ_25_26 2 false 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s16 : ctcSCd 25 26 8 ctcZ_25_26 2 false 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s17_t00 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s17_t01 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 1 = true := by decide +kernel

theorem ctcZ_25_26_s17_t02 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 2 = true := by decide +kernel

theorem ctcZ_25_26_s17_t03 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 3 = true := by decide +kernel

theorem ctcZ_25_26_s17_t04 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 4 = true := by decide +kernel

theorem ctcZ_25_26_s17_t05 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 5 = true := by decide +kernel

theorem ctcZ_25_26_s17_t06 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 6 = true := by decide +kernel

theorem ctcZ_25_26_s17_t07 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 7 = true := by decide +kernel

theorem ctcZ_25_26_s17_t08 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 8 = true := by decide +kernel

theorem ctcZ_25_26_s17_t09 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 9 = true := by decide +kernel

theorem ctcZ_25_26_s17_t10 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 10 = true := by decide +kernel

theorem ctcZ_25_26_s17_t11 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 11 = true := by decide +kernel

theorem ctcZ_25_26_s17_t12 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 12 = true := by decide +kernel

theorem ctcZ_25_26_s17_t13 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 13 = true := by decide +kernel

theorem ctcZ_25_26_s17_t14 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 14 = true := by decide +kernel

theorem ctcZ_25_26_s17_t15 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 15 = true := by decide +kernel

theorem ctcZ_25_26_s17_t16 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 16 = true := by decide +kernel

theorem ctcZ_25_26_s17_t17 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 17 = true := by decide +kernel

theorem ctcZ_25_26_s17_t18 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 18 = true := by decide +kernel

theorem ctcZ_25_26_s17_t19 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 19 = true := by decide +kernel

theorem ctcZ_25_26_s17_t20 : ctcSQ 25 26 ctcZ_25_26 2 false 2 0 20 = true := by decide +kernel

theorem ctcZ_25_26_s17 : ctcSCd 25 26 8 ctcZ_25_26 2 false 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide +kernel)
      (ctc_all_cons ctcZ_25_26_s17_t00 (ctc_all_cons ctcZ_25_26_s17_t01 (ctc_all_cons ctcZ_25_26_s17_t02 (ctc_all_cons ctcZ_25_26_s17_t03 (ctc_all_cons ctcZ_25_26_s17_t04 (ctc_all_cons ctcZ_25_26_s17_t05 (ctc_all_cons ctcZ_25_26_s17_t06 (ctc_all_cons ctcZ_25_26_s17_t07 (ctc_all_cons ctcZ_25_26_s17_t08 (ctc_all_cons ctcZ_25_26_s17_t09 (ctc_all_cons ctcZ_25_26_s17_t10 (ctc_all_cons ctcZ_25_26_s17_t11 (ctc_all_cons ctcZ_25_26_s17_t12 (ctc_all_cons ctcZ_25_26_s17_t13 (ctc_all_cons ctcZ_25_26_s17_t14 (ctc_all_cons ctcZ_25_26_s17_t15 (ctc_all_cons ctcZ_25_26_s17_t16 (ctc_all_cons ctcZ_25_26_s17_t17 (ctc_all_cons ctcZ_25_26_s17_t18 (ctc_all_cons ctcZ_25_26_s17_t19 (ctc_all_cons ctcZ_25_26_s17_t20 ctc_all_nil))))))))))))))))))))))

theorem ctcZ_25_26_s18 : ctcSEx 25 26 2 true 0 = true := by decide +kernel

theorem ctcZ_25_26_s19 : ctcSCd 25 26 8 ctcZ_25_26 2 true 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s20 : ctcSCd 25 26 8 ctcZ_25_26 2 true 2 0 = true := by decide +kernel

theorem ctcZ_25_26_s21_t00 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s21_t01 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 1 = true := by decide +kernel

theorem ctcZ_25_26_s21_t02 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 2 = true := by decide +kernel

theorem ctcZ_25_26_s21_t03 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 3 = true := by decide +kernel

theorem ctcZ_25_26_s21_t04 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 4 = true := by decide +kernel

theorem ctcZ_25_26_s21_t05 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 5 = true := by decide +kernel

theorem ctcZ_25_26_s21_t06 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 6 = true := by decide +kernel

theorem ctcZ_25_26_s21_t07 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 7 = true := by decide +kernel

theorem ctcZ_25_26_s21_t08 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 8 = true := by decide +kernel

theorem ctcZ_25_26_s21_t09 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 9 = true := by decide +kernel

theorem ctcZ_25_26_s21_t10 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 10 = true := by decide +kernel

theorem ctcZ_25_26_s21_t11 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 11 = true := by decide +kernel

theorem ctcZ_25_26_s21_t12 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 12 = true := by decide +kernel

theorem ctcZ_25_26_s21_t13 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 13 = true := by decide +kernel

theorem ctcZ_25_26_s21_t14 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 14 = true := by decide +kernel

theorem ctcZ_25_26_s21_t15 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 15 = true := by decide +kernel

theorem ctcZ_25_26_s21_t16 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 16 = true := by decide +kernel

theorem ctcZ_25_26_s21_t17 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 17 = true := by decide +kernel

theorem ctcZ_25_26_s21_t18 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 18 = true := by decide +kernel

theorem ctcZ_25_26_s21_t19 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 19 = true := by decide +kernel

theorem ctcZ_25_26_s21_t20 : ctcSQ 25 26 ctcZ_25_26 2 true 3 0 20 = true := by decide +kernel

theorem ctcZ_25_26_s21 : ctcSCd 25 26 8 ctcZ_25_26 2 true 3 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide +kernel)
      (ctc_all_cons ctcZ_25_26_s21_t00 (ctc_all_cons ctcZ_25_26_s21_t01 (ctc_all_cons ctcZ_25_26_s21_t02 (ctc_all_cons ctcZ_25_26_s21_t03 (ctc_all_cons ctcZ_25_26_s21_t04 (ctc_all_cons ctcZ_25_26_s21_t05 (ctc_all_cons ctcZ_25_26_s21_t06 (ctc_all_cons ctcZ_25_26_s21_t07 (ctc_all_cons ctcZ_25_26_s21_t08 (ctc_all_cons ctcZ_25_26_s21_t09 (ctc_all_cons ctcZ_25_26_s21_t10 (ctc_all_cons ctcZ_25_26_s21_t11 (ctc_all_cons ctcZ_25_26_s21_t12 (ctc_all_cons ctcZ_25_26_s21_t13 (ctc_all_cons ctcZ_25_26_s21_t14 (ctc_all_cons ctcZ_25_26_s21_t15 (ctc_all_cons ctcZ_25_26_s21_t16 (ctc_all_cons ctcZ_25_26_s21_t17 (ctc_all_cons ctcZ_25_26_s21_t18 (ctc_all_cons ctcZ_25_26_s21_t19 (ctc_all_cons ctcZ_25_26_s21_t20 ctc_all_nil))))))))))))))))))))))

theorem ctcZ_25_26_s22 : ctcSCd 25 26 8 ctcZ_25_26 3 false 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s23 : ctcSCd 25 26 8 ctcZ_25_26 3 false 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s24_t00 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s24_t01 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 1 = true := by decide +kernel

theorem ctcZ_25_26_s24_t02 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 2 = true := by decide +kernel

theorem ctcZ_25_26_s24_t03 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 3 = true := by decide +kernel

theorem ctcZ_25_26_s24_t04 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 4 = true := by decide +kernel

theorem ctcZ_25_26_s24_t05 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 5 = true := by decide +kernel

theorem ctcZ_25_26_s24_t06 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 6 = true := by decide +kernel

theorem ctcZ_25_26_s24_t07 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 7 = true := by decide +kernel

theorem ctcZ_25_26_s24_t08 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 8 = true := by decide +kernel

theorem ctcZ_25_26_s24_t09 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 9 = true := by decide +kernel

theorem ctcZ_25_26_s24_t10 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 10 = true := by decide +kernel

theorem ctcZ_25_26_s24_t11 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 11 = true := by decide +kernel

theorem ctcZ_25_26_s24_t12 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 12 = true := by decide +kernel

theorem ctcZ_25_26_s24_t13 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 13 = true := by decide +kernel

theorem ctcZ_25_26_s24_t14 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 14 = true := by decide +kernel

theorem ctcZ_25_26_s24_t15 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 15 = true := by decide +kernel

theorem ctcZ_25_26_s24_t16 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 16 = true := by decide +kernel

theorem ctcZ_25_26_s24_t17 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 17 = true := by decide +kernel

theorem ctcZ_25_26_s24_t18 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 18 = true := by decide +kernel

theorem ctcZ_25_26_s24_t19 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 19 = true := by decide +kernel

theorem ctcZ_25_26_s24_t20 : ctcSQ 25 26 ctcZ_25_26 3 false 2 0 20 = true := by decide +kernel

theorem ctcZ_25_26_s24 : ctcSCd 25 26 8 ctcZ_25_26 3 false 2 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide +kernel)
      (ctc_all_cons ctcZ_25_26_s24_t00 (ctc_all_cons ctcZ_25_26_s24_t01 (ctc_all_cons ctcZ_25_26_s24_t02 (ctc_all_cons ctcZ_25_26_s24_t03 (ctc_all_cons ctcZ_25_26_s24_t04 (ctc_all_cons ctcZ_25_26_s24_t05 (ctc_all_cons ctcZ_25_26_s24_t06 (ctc_all_cons ctcZ_25_26_s24_t07 (ctc_all_cons ctcZ_25_26_s24_t08 (ctc_all_cons ctcZ_25_26_s24_t09 (ctc_all_cons ctcZ_25_26_s24_t10 (ctc_all_cons ctcZ_25_26_s24_t11 (ctc_all_cons ctcZ_25_26_s24_t12 (ctc_all_cons ctcZ_25_26_s24_t13 (ctc_all_cons ctcZ_25_26_s24_t14 (ctc_all_cons ctcZ_25_26_s24_t15 (ctc_all_cons ctcZ_25_26_s24_t16 (ctc_all_cons ctcZ_25_26_s24_t17 (ctc_all_cons ctcZ_25_26_s24_t18 (ctc_all_cons ctcZ_25_26_s24_t19 (ctc_all_cons ctcZ_25_26_s24_t20 ctc_all_nil))))))))))))))))))))))

theorem ctcZ_25_26_s25 : ctcSEx 25 26 3 true 0 = true := by decide +kernel

theorem ctcZ_25_26_s26 : ctcSCd 25 26 8 ctcZ_25_26 3 true 1 0 = true := by decide +kernel

theorem ctcZ_25_26_s27 : ctcSCd 25 26 8 ctcZ_25_26 3 true 2 0 = true := by decide +kernel

theorem ctcZ_25_26_s28_t00 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 0 = true := by decide +kernel

theorem ctcZ_25_26_s28_t01 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 1 = true := by decide +kernel

theorem ctcZ_25_26_s28_t02 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 2 = true := by decide +kernel

theorem ctcZ_25_26_s28_t03 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 3 = true := by decide +kernel

theorem ctcZ_25_26_s28_t04 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 4 = true := by decide +kernel

theorem ctcZ_25_26_s28_t05 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 5 = true := by decide +kernel

theorem ctcZ_25_26_s28_t06 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 6 = true := by decide +kernel

theorem ctcZ_25_26_s28_t07 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 7 = true := by decide +kernel

theorem ctcZ_25_26_s28_t08 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 8 = true := by decide +kernel

theorem ctcZ_25_26_s28_t09 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 9 = true := by decide +kernel

theorem ctcZ_25_26_s28_t10 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 10 = true := by decide +kernel

theorem ctcZ_25_26_s28_t11 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 11 = true := by decide +kernel

theorem ctcZ_25_26_s28_t12 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 12 = true := by decide +kernel

theorem ctcZ_25_26_s28_t13 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 13 = true := by decide +kernel

theorem ctcZ_25_26_s28_t14 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 14 = true := by decide +kernel

theorem ctcZ_25_26_s28_t15 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 15 = true := by decide +kernel

theorem ctcZ_25_26_s28_t16 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 16 = true := by decide +kernel

theorem ctcZ_25_26_s28_t17 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 17 = true := by decide +kernel

theorem ctcZ_25_26_s28_t18 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 18 = true := by decide +kernel

theorem ctcZ_25_26_s28_t19 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 19 = true := by decide +kernel

theorem ctcZ_25_26_s28_t20 : ctcSQ 25 26 ctcZ_25_26 3 true 3 0 20 = true := by decide +kernel

theorem ctcZ_25_26_s28 : ctcSCd 25 26 8 ctcZ_25_26 3 true 3 0 = true :=
  ctcSCd_of_steps (by decide +kernel)
    (ctcSRuns_of_steps [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20] (by decide +kernel)
      (ctc_all_cons ctcZ_25_26_s28_t00 (ctc_all_cons ctcZ_25_26_s28_t01 (ctc_all_cons ctcZ_25_26_s28_t02 (ctc_all_cons ctcZ_25_26_s28_t03 (ctc_all_cons ctcZ_25_26_s28_t04 (ctc_all_cons ctcZ_25_26_s28_t05 (ctc_all_cons ctcZ_25_26_s28_t06 (ctc_all_cons ctcZ_25_26_s28_t07 (ctc_all_cons ctcZ_25_26_s28_t08 (ctc_all_cons ctcZ_25_26_s28_t09 (ctc_all_cons ctcZ_25_26_s28_t10 (ctc_all_cons ctcZ_25_26_s28_t11 (ctc_all_cons ctcZ_25_26_s28_t12 (ctc_all_cons ctcZ_25_26_s28_t13 (ctc_all_cons ctcZ_25_26_s28_t14 (ctc_all_cons ctcZ_25_26_s28_t15 (ctc_all_cons ctcZ_25_26_s28_t16 (ctc_all_cons ctcZ_25_26_s28_t17 (ctc_all_cons ctcZ_25_26_s28_t18 (ctc_all_cons ctcZ_25_26_s28_t19 (ctc_all_cons ctcZ_25_26_s28_t20 ctc_all_nil))))))))))))))))))))))

theorem ctcZ_25_26_covS : ctcCoverS 25 26 8 ctcZ_25_26 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, true, 0), (0, true, 1), (0, true, 2), (0, true, 3), (1, false, 0), (1, false, 1), (1, false, 2), (1, true, 0), (1, true, 1), (1, true, 2), (1, true, 3), (2, false, 0), (2, false, 1), (2, false, 2), (2, true, 0), (2, true, 1), (2, true, 2), (2, true, 3), (3, false, 0), (3, false, 1), (3, false, 2), (3, true, 0), (3, true, 1), (3, true, 2), (3, true, 3)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s03)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_26_s04)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s06)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s08)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s09)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s10)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_26_s11)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s12)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s15)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s16)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s17)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_26_s18)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s19)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s20)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s21)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s24)
    (ctc_all_cons (ctcSC_of_ex ctcZ_25_26_s25)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s26)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s27)
    (ctc_all_cons (ctcSC_of_d ctcZ_25_26_s28)
    ctc_all_nil))))))))))))))))))))))))))))

theorem ctcZ_25_26_dat : ctcPairData 25 26 = true := by decide +kernel

/-- **The pair (25,26)** for every face length. -/
theorem ctc_pairZ_25_26 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 25 26 :=
  ctc_pairOK_of_runs H Lmin 25 26 8 ctcZ_25_26 ctcZ_25_26_ok ctcZ_25_26_covD ctcZ_25_26_covS ctcZ_25_26_dat (by decide) (by decide)

#print axioms ctc_pairZ_25_26

end Erdos64.Planar.HK.S3.Tree
