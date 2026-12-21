import FiftyScience
import Mathlib.Data.Nat.Bitwise

namespace Balanced.Fifty
open Finset
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

/-- Original mask, reflected mask and diameter. -/
def pairs : List (ℕ × ℕ × ℤ) :=
  [(1099511627775, 1099511627775, 39),
   (4947802324991, 8796093022193, 42),
   (6871947673599, 8796093022179, 42),
   (5428838662143, 8796093022137, 42),
   (7112465842175, 8796093022067, 42),
   (3848290697211, 3848290697211, 41),
   (7146825580539, 7696581394419, 42),
   (11544872091643, 15393162788837, 43),
   (28862180229115, 30786325577611, 44),
   (12506944765947, 15393162788781, 43),
   (12644379525115, 15393160691693, 43),
   (29961687662587, 30786321383323, 44),
   (7696579297275, 7696579297275, 42),
   (14293649063931, 15393158594547, 43),
   (23089742086139, 30786317189093, 44),
   (25013887434747, 30786317189037, 44),
   (15393156497403, 15393156497403, 43),
   (28587296030715, 30786312994803, 44),
   (30786310897659, 30786310897659, 44),
   (12094627905467, 15255723835381, 43),
   (13194135338939, 15255721738237, 43),
   (30511443476411, 30511443476411, 44),
   (29137058136027, 30236569763787, 44),
   (59785944760283, 60473139527323, 45),
   (30236565569499, 30236565569499, 44),
   (25288765341659, 30236561375213, 44),
   (59923383709659, 60464549592987, 45),
   (25288767438747, 29961691856877, 44),
   (59923383713691, 59923383713691, 45),
   (57174600449947, 59923375325171, 45),
   (57174604644235, 57724360458227, 45),
   (14293651161075, 14293651161075, 43),
   (23089744183283, 28587302322149, 44),
   (25013889531891, 28587302322093, 44),
   (25288759050227, 28587300225005, 44),
   (28587298127859, 28587298127859, 44),
   (46179484172275, 57174596255717, 45),
   (54975577194483, 57174596255715, 45),
   (50027774869491, 57174596255661, 45),
   (57174592061427, 57174592061427, 45),
   (25288767438803, 28037546508269, 44),
   (54975581388771, 54975581388771, 45),
   (6047313952765, 6597069766645, 42),
   (6597067669501, 6597067669501, 42),
   (12644383719405, 12644383719405, 43),
   (46179488366509, 50027779063781, 45),
   (50027779063725, 50027779063725, 45),
   (46179488366565, 46179488366565, 45),
   (92358968344549, 92358968344549, 46),
   (43430709297081, 43430709297081, 45)]

def titles := pairs.map Prod.fst
def examples := options.map points
def classes := titles.map points

private theorem nonneg {x : ℤ} {a : ℕ} (m : x ∈ points a) : 0 ≤ x :=
  (mem_Icc.mp (mem_filter.mp m).1).1

private theorem support : ∀ m ∈ options, m < 2^47 ∧ 0 ∈ points m := by
  decide +kernel

theorem coding {x y : ℕ} (h : x ∈ options) (k : y ∈ options) (e : points x = points y) :
    x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases b : i < 47
  · have c : (i : ℤ) ∈ Icc (0 : ℤ) 46 := mem_Icc.mpr (by omega)
    have z := Finset.ext_iff.mp e (i : ℤ)
    simp only [points, mem_filter, c, true_and, Int.toNat_natCast] at z
    exact Bool.eq_iff_iff.mpr z
  · have le : 2^47 ≤ (2 : ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_eq_false_of_lt ((support x h).1.trans_le le),
      Nat.testBit_eq_false_of_lt ((support y k).1.trans_le le)]

private theorem good : ∀ t ∈ pairs, t.1 ∈ options ∧ t.2.1 ∈ options ∧
    (t.2.1 ∈ titles → t.2.1 = t.1) := by
  decide +kernel

private theorem maps : ∀ t ∈ pairs,
    (points t.1).image (fun z => t.2.2 - z) = points t.2.1 := by
  decide +kernel

private theorem every : ∀ m ∈ options, ∃ t ∈ pairs, m = t.1 ∨ m = t.2.1 := by
  decide +kernel

private theorem title {a : ℕ} (m : a ∈ titles) : a ∈ options := by
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  exact (good t h).1

theorem size : examples.Nodup ∧ examples.length = 82 ∧ classes.Nodup ∧ classes.length = 50 := by
  have a : options.Nodup := by decide +kernel
  have b : titles.Nodup := by decide +kernel
  exact ⟨List.Nodup.map_on (fun _ x _ y => coding x y) a,
    by rw [examples, List.length_map]; rfl,
    List.Nodup.map_on (fun _ x _ y => coding (title x) (title y)) b,
    by rw [classes, List.length_map]; rfl⟩

theorem genuine {A : Finset ℤ} (a : A ∈ classes) : A ∈ examples := by
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp a
  exact List.mem_map.mpr ⟨m,title h,rfl⟩

theorem placed {A : Finset ℤ} (a : A ∈ examples) :
    A ⊆ Icc 0 46 ∧ 0 ∈ A ∧ A.card = 40 := by
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp a
  exact ⟨filter_subset _ _,(support m h).2,card_checked m h⟩

theorem orientations {A : Finset ℤ} (a : A ∈ examples) :
    ∃ B ∈ classes, A = B ∨ ∃ c : ℤ, A = B.image (fun z => c - z) := by
  obtain ⟨m,h,rfl⟩ := List.mem_map.mp a
  obtain ⟨t,u,y⟩ := every m h
  have z : t.1 ∈ titles := List.mem_map.mpr ⟨t,u,rfl⟩
  refine ⟨points t.1, List.mem_map.mpr ⟨_,z,rfl⟩,?_⟩
  rcases y with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨t.2.2,(maps t u).symm⟩

theorem unique {A B : Finset ℤ} (a : A ∈ classes) (b : B ∈ classes) (c : ℤ)
    (e : B = A.image (fun z => c - z)) : A = B := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp b
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  have hx := good t ht
  have az := (support y (title hy)).2
  have bz := (support t.2.1 hx.2.1).2
  rw [e] at az
  rw [← maps t ht] at bz
  obtain ⟨u,hu,uc⟩ := mem_image.mp az
  obtain ⟨v,hv,vd⟩ := mem_image.mp bz
  have cu : t.2.2 - u ∈ points t.2.1 := by rw [← maps t ht]; exact mem_image_of_mem _ hu
  have cv : c - v ∈ points y := by rw [e]; exact mem_image_of_mem _ hv
  have eq : c = t.2.2 := by
    have := nonneg cu
    have := nonneg cv
    omega
  rw [eq,maps t ht] at e
  have same := coding (title hy) hx.2.1 e
  subst y
  exact congrArg points (hx.2.2 hy).symm

#print axioms size
#print axioms orientations
#print axioms unique
end Balanced.Fifty
