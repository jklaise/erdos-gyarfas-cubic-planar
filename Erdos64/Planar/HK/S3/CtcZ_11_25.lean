/-
Erdős Problem 64 for cubic planar graphs: the pair (11,25) for every face length (Track CTC, CCert runs; final module
with the per-class covS split, written by `CTC/scripts/ctc3_final.py` from the final of `CTC/scripts/ctc_splitgen.py`).
-/
module

public import Erdos64.Planar.HK.S3.CtcZ_11_25_p01
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p02
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p03
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p04
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p05
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p06
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p07
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p08
public import Erdos64.Planar.HK.S3.CtcZ_11_25_p09
public import Erdos64.Planar.HK.S3.CtcZ_11_25_x01
public import Erdos64.Planar.HK.S3.CtcZ_11_25_x02
public import Erdos64.Planar.HK.S3.CtcZ_11_25_x03
public import Erdos64.Planar.HK.S3.CtcCovSplit

@[expose] public section

namespace Erdos64.Planar.HK.S3.Tree

open SimpleGraph Finset Erdos64.Planar Erdos64.Planar.HK.S3

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

def ctcZ_11_25_c01 : List CRun := [ctcZ_11_25_r001, ctcZ_11_25_r002, ctcZ_11_25_r003, ctcZ_11_25_r004, ctcZ_11_25_r005, ctcZ_11_25_r006, ctcZ_11_25_r007, ctcZ_11_25_r008, ctcZ_11_25_r009, ctcZ_11_25_r010, ctcZ_11_25_r011, ctcZ_11_25_r012, ctcZ_11_25_r013, ctcZ_11_25_r014, ctcZ_11_25_r015, ctcZ_11_25_r016, ctcZ_11_25_r017, ctcZ_11_25_r018, ctcZ_11_25_r019, ctcZ_11_25_r020, ctcZ_11_25_r021, ctcZ_11_25_r022, ctcZ_11_25_r023, ctcZ_11_25_r024, ctcZ_11_25_r025, ctcZ_11_25_r026, ctcZ_11_25_r027, ctcZ_11_25_r028, ctcZ_11_25_r029, ctcZ_11_25_r030, ctcZ_11_25_r031, ctcZ_11_25_r032]

theorem ctcZ_11_25_c01_ok : (ctcZ_11_25_c01).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25_c01, List.all_cons, List.all_nil, ctcZ_11_25_r001_ok, ctcZ_11_25_r002_ok, ctcZ_11_25_r003_ok, ctcZ_11_25_r004_ok, ctcZ_11_25_r005_ok, ctcZ_11_25_r006_ok, ctcZ_11_25_r007_ok, ctcZ_11_25_r008_ok, ctcZ_11_25_r009_ok, ctcZ_11_25_r010_ok, ctcZ_11_25_r011_ok, ctcZ_11_25_r012_ok, ctcZ_11_25_r013_ok, ctcZ_11_25_r014_ok, ctcZ_11_25_r015_ok, ctcZ_11_25_r016_ok, ctcZ_11_25_r017_ok, ctcZ_11_25_r018_ok, ctcZ_11_25_r019_ok, ctcZ_11_25_r020_ok, ctcZ_11_25_r021_ok, ctcZ_11_25_r022_ok, ctcZ_11_25_r023_ok, ctcZ_11_25_r024_ok, ctcZ_11_25_r025_ok, ctcZ_11_25_r026_ok, ctcZ_11_25_r027_ok, ctcZ_11_25_r028_ok, ctcZ_11_25_r029_ok, ctcZ_11_25_r030_ok, ctcZ_11_25_r031_ok, ctcZ_11_25_r032_ok, Bool.and_self, Bool.and_true]

def ctcZ_11_25_c02 : List CRun := [ctcZ_11_25_r033, ctcZ_11_25_r034, ctcZ_11_25_r035, ctcZ_11_25_r036, ctcZ_11_25_r037, ctcZ_11_25_r038, ctcZ_11_25_r039, ctcZ_11_25_r040, ctcZ_11_25_r041, ctcZ_11_25_r042, ctcZ_11_25_r043, ctcZ_11_25_r044, ctcZ_11_25_r045, ctcZ_11_25_r046, ctcZ_11_25_r047, ctcZ_11_25_r048, ctcZ_11_25_r049, ctcZ_11_25_r050, ctcZ_11_25_r051, ctcZ_11_25_r052, ctcZ_11_25_r053, ctcZ_11_25_r054, ctcZ_11_25_r055, ctcZ_11_25_r056, ctcZ_11_25_r057, ctcZ_11_25_r058, ctcZ_11_25_r059, ctcZ_11_25_r060, ctcZ_11_25_r061, ctcZ_11_25_r062, ctcZ_11_25_r063, ctcZ_11_25_r064]

theorem ctcZ_11_25_c02_ok : (ctcZ_11_25_c02).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25_c02, List.all_cons, List.all_nil, ctcZ_11_25_r033_ok, ctcZ_11_25_r034_ok, ctcZ_11_25_r035_ok, ctcZ_11_25_r036_ok, ctcZ_11_25_r037_ok, ctcZ_11_25_r038_ok, ctcZ_11_25_r039_ok, ctcZ_11_25_r040_ok, ctcZ_11_25_r041_ok, ctcZ_11_25_r042_ok, ctcZ_11_25_r043_ok, ctcZ_11_25_r044_ok, ctcZ_11_25_r045_ok, ctcZ_11_25_r046_ok, ctcZ_11_25_r047_ok, ctcZ_11_25_r048_ok, ctcZ_11_25_r049_ok, ctcZ_11_25_r050_ok, ctcZ_11_25_r051_ok, ctcZ_11_25_r052_ok, ctcZ_11_25_r053_ok, ctcZ_11_25_r054_ok, ctcZ_11_25_r055_ok, ctcZ_11_25_r056_ok, ctcZ_11_25_r057_ok, ctcZ_11_25_r058_ok, ctcZ_11_25_r059_ok, ctcZ_11_25_r060_ok, ctcZ_11_25_r061_ok, ctcZ_11_25_r062_ok, ctcZ_11_25_r063_ok, ctcZ_11_25_r064_ok, Bool.and_self, Bool.and_true]

def ctcZ_11_25_c03 : List CRun := [ctcZ_11_25_r065, ctcZ_11_25_r066, ctcZ_11_25_r067, ctcZ_11_25_r068, ctcZ_11_25_r069, ctcZ_11_25_r070, ctcZ_11_25_r071, ctcZ_11_25_r072]

theorem ctcZ_11_25_c03_ok : (ctcZ_11_25_c03).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25_c03, List.all_cons, List.all_nil, ctcZ_11_25_r065_ok, ctcZ_11_25_r066_ok, ctcZ_11_25_r067_ok, ctcZ_11_25_r068_ok, ctcZ_11_25_r069_ok, ctcZ_11_25_r070_ok, ctcZ_11_25_r071_ok, ctcZ_11_25_r072_ok, Bool.and_self, Bool.and_true]

def ctcZ_11_25_c04 : List CRun := ctcZ_11_25_g001 ++ ctcZ_11_25_g002 ++ ctcZ_11_25_g003 ++ ctcZ_11_25_g004 ++ ctcZ_11_25_g005 ++ ctcZ_11_25_g006 ++ ctcZ_11_25_g007 ++ ctcZ_11_25_g008 ++ ctcZ_11_25_g009 ++ ctcZ_11_25_g010 ++ ctcZ_11_25_g011 ++ ctcZ_11_25_g012 ++ ctcZ_11_25_g013 ++ ctcZ_11_25_g014 ++ ctcZ_11_25_g015 ++ ctcZ_11_25_g016 ++ ctcZ_11_25_g017 ++ ctcZ_11_25_g018 ++ ctcZ_11_25_g019 ++ ctcZ_11_25_g020 ++ ctcZ_11_25_g021 ++ ctcZ_11_25_g022 ++ ctcZ_11_25_g023 ++ ctcZ_11_25_g024 ++ ctcZ_11_25_g025 ++ ctcZ_11_25_g026 ++ ctcZ_11_25_g027 ++ ctcZ_11_25_g028 ++ ctcZ_11_25_g029 ++ ctcZ_11_25_g030 ++ ctcZ_11_25_g031 ++ ctcZ_11_25_g032

theorem ctcZ_11_25_c04_ok : (ctcZ_11_25_c04).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25_c04, List.all_append, ctcZ_11_25_g001_ok, ctcZ_11_25_g002_ok, ctcZ_11_25_g003_ok, ctcZ_11_25_g004_ok, ctcZ_11_25_g005_ok, ctcZ_11_25_g006_ok, ctcZ_11_25_g007_ok, ctcZ_11_25_g008_ok, ctcZ_11_25_g009_ok, ctcZ_11_25_g010_ok, ctcZ_11_25_g011_ok, ctcZ_11_25_g012_ok, ctcZ_11_25_g013_ok, ctcZ_11_25_g014_ok, ctcZ_11_25_g015_ok, ctcZ_11_25_g016_ok, ctcZ_11_25_g017_ok, ctcZ_11_25_g018_ok, ctcZ_11_25_g019_ok, ctcZ_11_25_g020_ok, ctcZ_11_25_g021_ok, ctcZ_11_25_g022_ok, ctcZ_11_25_g023_ok, ctcZ_11_25_g024_ok, ctcZ_11_25_g025_ok, ctcZ_11_25_g026_ok, ctcZ_11_25_g027_ok, ctcZ_11_25_g028_ok, ctcZ_11_25_g029_ok, ctcZ_11_25_g030_ok, ctcZ_11_25_g031_ok, ctcZ_11_25_g032_ok, Bool.and_self]

def ctcZ_11_25_c05 : List CRun := ctcZ_11_25_g033 ++ ctcZ_11_25_g034 ++ ctcZ_11_25_g035 ++ ctcZ_11_25_g036 ++ ctcZ_11_25_g037 ++ ctcZ_11_25_g038 ++ ctcZ_11_25_g039 ++ ctcZ_11_25_g040 ++ ctcZ_11_25_g041 ++ ctcZ_11_25_g042 ++ ctcZ_11_25_g043 ++ ctcZ_11_25_g044 ++ ctcZ_11_25_g045 ++ ctcZ_11_25_g046 ++ ctcZ_11_25_g047 ++ ctcZ_11_25_g048 ++ ctcZ_11_25_g049 ++ ctcZ_11_25_g050 ++ ctcZ_11_25_g051 ++ ctcZ_11_25_g052 ++ ctcZ_11_25_g053 ++ ctcZ_11_25_g054 ++ ctcZ_11_25_g055 ++ ctcZ_11_25_g056 ++ ctcZ_11_25_g057 ++ ctcZ_11_25_g058 ++ ctcZ_11_25_g059 ++ ctcZ_11_25_g060 ++ ctcZ_11_25_g061 ++ ctcZ_11_25_g062 ++ ctcZ_11_25_g063 ++ ctcZ_11_25_g064

theorem ctcZ_11_25_c05_ok : (ctcZ_11_25_c05).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25_c05, List.all_append, ctcZ_11_25_g033_ok, ctcZ_11_25_g034_ok, ctcZ_11_25_g035_ok, ctcZ_11_25_g036_ok, ctcZ_11_25_g037_ok, ctcZ_11_25_g038_ok, ctcZ_11_25_g039_ok, ctcZ_11_25_g040_ok, ctcZ_11_25_g041_ok, ctcZ_11_25_g042_ok, ctcZ_11_25_g043_ok, ctcZ_11_25_g044_ok, ctcZ_11_25_g045_ok, ctcZ_11_25_g046_ok, ctcZ_11_25_g047_ok, ctcZ_11_25_g048_ok, ctcZ_11_25_g049_ok, ctcZ_11_25_g050_ok, ctcZ_11_25_g051_ok, ctcZ_11_25_g052_ok, ctcZ_11_25_g053_ok, ctcZ_11_25_g054_ok, ctcZ_11_25_g055_ok, ctcZ_11_25_g056_ok, ctcZ_11_25_g057_ok, ctcZ_11_25_g058_ok, ctcZ_11_25_g059_ok, ctcZ_11_25_g060_ok, ctcZ_11_25_g061_ok, ctcZ_11_25_g062_ok, ctcZ_11_25_g063_ok, ctcZ_11_25_g064_ok, Bool.and_self]

def ctcZ_11_25_c06 : List CRun := ctcZ_11_25_g065 ++ ctcZ_11_25_g066 ++ ctcZ_11_25_g067 ++ ctcZ_11_25_g068 ++ ctcZ_11_25_g069 ++ ctcZ_11_25_g070 ++ ctcZ_11_25_g071 ++ ctcZ_11_25_g072 ++ ctcZ_11_25_g073 ++ ctcZ_11_25_g074 ++ ctcZ_11_25_g075 ++ ctcZ_11_25_g076 ++ ctcZ_11_25_g077 ++ ctcZ_11_25_g078 ++ ctcZ_11_25_g079 ++ ctcZ_11_25_g080 ++ ctcZ_11_25_g081 ++ ctcZ_11_25_g082 ++ ctcZ_11_25_g083 ++ ctcZ_11_25_g084 ++ ctcZ_11_25_g085 ++ ctcZ_11_25_g086 ++ ctcZ_11_25_g087 ++ ctcZ_11_25_g088 ++ ctcZ_11_25_g089 ++ ctcZ_11_25_c01 ++ ctcZ_11_25_c02 ++ ctcZ_11_25_c03

theorem ctcZ_11_25_c06_ok : (ctcZ_11_25_c06).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25_c06, List.all_append, ctcZ_11_25_g065_ok, ctcZ_11_25_g066_ok, ctcZ_11_25_g067_ok, ctcZ_11_25_g068_ok, ctcZ_11_25_g069_ok, ctcZ_11_25_g070_ok, ctcZ_11_25_g071_ok, ctcZ_11_25_g072_ok, ctcZ_11_25_g073_ok, ctcZ_11_25_g074_ok, ctcZ_11_25_g075_ok, ctcZ_11_25_g076_ok, ctcZ_11_25_g077_ok, ctcZ_11_25_g078_ok, ctcZ_11_25_g079_ok, ctcZ_11_25_g080_ok, ctcZ_11_25_g081_ok, ctcZ_11_25_g082_ok, ctcZ_11_25_g083_ok, ctcZ_11_25_g084_ok, ctcZ_11_25_g085_ok, ctcZ_11_25_g086_ok, ctcZ_11_25_g087_ok, ctcZ_11_25_g088_ok, ctcZ_11_25_g089_ok, ctcZ_11_25_c01_ok, ctcZ_11_25_c02_ok, ctcZ_11_25_c03_ok, Bool.and_self]

def ctcZ_11_25 : List CRun := ctcZ_11_25_c04 ++ ctcZ_11_25_c05 ++ ctcZ_11_25_c06

theorem ctcZ_11_25_ok : (ctcZ_11_25).all (ctcRunChk 11 25) = true := by
  simp only [ctcZ_11_25, List.all_append, ctcZ_11_25_c04_ok, ctcZ_11_25_c05_ok, ctcZ_11_25_c06_ok, Bool.and_self]

theorem ctcZ_11_25_covD : ctcCoverD 11 25 7 ctcZ_11_25 = true := by decide +kernel

theorem ctcZ_11_25_s01 : ctcSCd 11 25 7 ctcZ_11_25 0 false 0 0 = true := by decide +kernel

theorem ctcZ_11_25_s02 : ctcSCd 11 25 7 ctcZ_11_25 0 false 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s03 : ctcSCd 11 25 7 ctcZ_11_25 0 false 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s04 : ctcSEx 11 25 0 true 0 = true := by decide +kernel

theorem ctcZ_11_25_s05 : ctcSCd 11 25 7 ctcZ_11_25 0 true 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s06 : ctcSCd 11 25 7 ctcZ_11_25 0 true 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s07 : ctcSCd 11 25 7 ctcZ_11_25 1 false 0 0 = true := by decide +kernel

theorem ctcZ_11_25_s08 : ctcSCd 11 25 7 ctcZ_11_25 1 false 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s09 : ctcSCd 11 25 7 ctcZ_11_25 1 false 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s10 : ctcSEx 11 25 1 true 0 = true := by decide +kernel

theorem ctcZ_11_25_s11 : ctcSCd 11 25 7 ctcZ_11_25 1 true 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s12 : ctcSCd 11 25 7 ctcZ_11_25 1 true 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s13 : ctcSCd 11 25 7 ctcZ_11_25 2 false 0 0 = true := by decide +kernel

theorem ctcZ_11_25_s14 : ctcSCd 11 25 7 ctcZ_11_25 2 false 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s15 : ctcSCd 11 25 7 ctcZ_11_25 2 false 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s16 : ctcSEx 11 25 2 true 0 = true := by decide +kernel

theorem ctcZ_11_25_s17 : ctcSCd 11 25 7 ctcZ_11_25 2 true 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s18 : ctcSCd 11 25 7 ctcZ_11_25 2 true 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s19 : ctcSCd 11 25 7 ctcZ_11_25 3 false 0 0 = true := by decide +kernel

theorem ctcZ_11_25_s20 : ctcSCd 11 25 7 ctcZ_11_25 3 false 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s21 : ctcSCd 11 25 7 ctcZ_11_25 3 false 2 0 = true := by decide +kernel

theorem ctcZ_11_25_s22 : ctcSEx 11 25 3 true 0 = true := by decide +kernel

theorem ctcZ_11_25_s23 : ctcSCd 11 25 7 ctcZ_11_25 3 true 1 0 = true := by decide +kernel

theorem ctcZ_11_25_s24 : ctcSCd 11 25 7 ctcZ_11_25 3 true 2 0 = true := by decide +kernel

theorem ctcZ_11_25_covS : ctcCoverS 11 25 7 ctcZ_11_25 = true :=
  ctcCoverS_of_cls [(0, false, 0), (0, false, 1), (0, false, 2), (0, true, 0), (0, true, 1), (0, true, 2), (1, false, 0), (1, false, 1), (1, false, 2), (1, true, 0), (1, true, 1), (1, true, 2), (2, false, 0), (2, false, 1), (2, false, 2), (2, true, 0), (2, true, 1), (2, true, 2), (3, false, 0), (3, false, 1), (3, false, 2), (3, true, 0), (3, true, 1), (3, true, 2)] (by decide +kernel)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s01)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s02)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s03)
    (ctc_all_cons (ctcSC_of_ex ctcZ_11_25_s04)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s05)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s06)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s07)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s08)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s09)
    (ctc_all_cons (ctcSC_of_ex ctcZ_11_25_s10)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s11)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s12)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s13)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s14)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s15)
    (ctc_all_cons (ctcSC_of_ex ctcZ_11_25_s16)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s17)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s18)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s19)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s20)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s21)
    (ctc_all_cons (ctcSC_of_ex ctcZ_11_25_s22)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s23)
    (ctc_all_cons (ctcSC_of_d ctcZ_11_25_s24)
    ctc_all_nil))))))))))))))))))))))))

theorem ctcZ_11_25_dat : ctcPairData 11 25 = true := by decide +kernel

/-- **The pair (11,25)** for every face length. -/
theorem ctc_pairZ_11_25 (H : HK.HKData G) (Lmin : ℕ) : TdxPairOK H Lmin 11 25 :=
  ctc_pairOK_of_runs H Lmin 11 25 7 ctcZ_11_25 ctcZ_11_25_ok ctcZ_11_25_covD ctcZ_11_25_covS ctcZ_11_25_dat (by decide) (by decide)

#print axioms ctc_pairZ_11_25

end Erdos64.Planar.HK.S3.Tree
