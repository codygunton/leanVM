module

public import ProverX64V3Clmul.KeccakGkr.OpenFolds2.Dispatch
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat
import ProverAsm.Heavy

/-!
# `step_sums::<2>`'s folds: the premises on the job hold together

`folds_premises_sat`: for every runtime and all 64 weights of one slot there are a host that has the code of the claim and of `BitFold::new`, and a
memory, in which `JobIn` holds with one group of one slot, of the second window. Both windows' slices are these weights. The host and the memory are made up. They show that the premises do not contradict each
other, and give no premise of `folds_dispatch` to any caller.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFolds2.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat (put put_get wbs)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)
open ProverX64V3Clmul.BitFold (newStack)
open ProverX64V3Clmul.KeccakGkr.OpenFolds

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okA : fnOk (symOf OpenStepSumsClosure02.code) ".LOpenStepSumsClosure02" 1000003 4096 OpenStepSumsClosure02.code = true := by decide +kernel
theorem okB : fnOk (symOf Field.BitFoldNew.code) ".LBitFoldNew" 1000003 4096 Field.BitFoldNew.code = true := by decide +kernel

/-- The claim's code and `BitFold::new`'s, as functions of the host. -/
def fnA : Fn := ⟨symOf OpenStepSumsClosure02.code, ".LOpenStepSumsClosure02", 1000003, 4096, _, okA⟩
def fnB : Fn := ⟨symOf Field.BitFoldNew.code, ".LBitFoldNew", 1000003, 4096, _, okB⟩

/-- The data labels: the runtime's GOT slots. -/
def labelsA : List Label := runtimeSyms.map gotLabel

theorem bytesA : bytes (joined [fnA, fnB]) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes [fnA, fnB]) (by decide +kernel)
theorem countA : labelsA.length ≤ 2 ^ 20 := by decide +kernel
theorem ownA : ([fnA, fnB].flatMap (·.own)).Nodup := by decide +kernel
theorem apartA : ∀ l ∈ labelsA, ownOf l ∉ [fnA, fnB].flatMap (·.own) := by decide +kernel

@[instance_reducible] def hostA : Host := placeHost [fnA, fnB] labelsA bytesA countA

/-! ## The memory -/

/-- The objects of words. -/
def wordsA : List (Nat × List Nat) :=
  [(0x2000000, [0x2010000]), (0x2010000, [0x2020000, 0x2030000]), (0x2020000, [0x3000000]), (0x2030000, [0x2040000, 0x2050000]),
    (0x2040000, [1, 0x2060000, 1]), (0x2050000, [0x2100000, 64, 0x2100000, 64]), (0x2060000, [1, 0x2070000, 1]), (0x2070000, [0])]

/-- The ranges that a claim reads. -/
def spansA : List (Nat × Nat) := (0x2100000, 1536) :: wordsA.map fun p ↦ (p.1, 8 * p.2.length)

/-- The bytes that a claim reads. -/
def readA (q : BitVec 64) : Prop := ∃ s ∈ spansA, InRange (BitVec.ofNat 64 s.1) s.2 q

variable (wt : Fin 64 → E)

def objsA : List (Nat × Nat × (Nat → UInt8)) :=
  (0x3000000, 56, fun _ ↦ 0) :: (0x2100000, 1536, fun i ↦ eB ((Array.ofFn wt).getD (i / 24) 0) (i % 24)) :: wordsA.map fun p ↦ (p.1, 8 * p.2.length, wbs p.2)

/-- The memory at the dispatch's start. -/
def memA : DataMem := put (objsA wt)

/-- The job: one group, of the second window's slot 0. -/
def layA : Lay 2 where
  e := 0x2000000#64
  clo := 0x2010000#64
  bp := 0x2020000#64
  f := 0x2030000#64
  gv := 0x2040000#64
  gp := 0x2060000#64
  wa := 0x2050000#64
  wp _ := 0x2100000#64
  buf := 0x3000000#64
  gs := [(1, [0])]
  sps := [0x2070000#64]
  wt _ := Array.ofFn wt

end

public section

theorem apart_spansA : SlotSlices.Sat.Apart ((0x3000000, 56) :: spansA) := by unfold SlotSlices.Sat.Apart; decide +kernel

variable (wt : Fin 64 → E)

theorem mem_getA {e : Nat × Nat × (Nat → UInt8)} (he : e ∈ objsA wt) {i : Nat} (hi : i < e.2.1) :
    (memA wt).get? (BitVec.ofNat 64 e.1 + BitVec.ofNat 64 i) = some (e.2.2 i) :=
  put_get _ (by rw [show (objsA wt).map (fun e ↦ (e.1, e.2.1)) = (0x3000000, 56) :: spansA from rfl]; exact apart_spansA) e he i hi

/-- A table of words is in memory if each is in `wordsA`. -/
theorem words_okA {l : List (BitVec 64 × Nat × Nat)}
    (h : ∀ t ∈ l, ∃ p ∈ wordsA, ∃ j < p.2.length, t.1 = BitVec.ofNat 64 p.1 ∧ t.2.1 = 8 * j ∧ t.2.2 = p.2.getD j 0 ∧ t.2.2 < 2 ^ 64) :
    ∀ t ∈ l, WordAt (memA wt) (t.1 + BitVec.ofNat 64 t.2.1) 8 t.2.2 := fun t ht ↦ by
  obtain ⟨p, hp, j, hj, e1, e2, e3, e4⟩ := h t ht
  have hm : (p.1, 8 * p.2.length, wbs p.2) ∈ objsA wt := List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map_of_mem (f := fun p : Nat × List Nat ↦ (p.1, 8 * p.2.length, wbs p.2)) hp))
  rw [e1, e2]
  refine wordAt_of_digits (by norm_num; exact e4) fun i hi ↦ ?_
  rw [add_off, mem_getA wt hm (i := 8 * j + i) (by show _ < 8 * p.2.length; omega), e3]
  unfold wbs
  dsimp only
  rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

theorem span_noWrapA {s : Nat × Nat} (h : s ∈ (0x3000000, 56) :: spansA) (hp : 0 < s.2) : (BitVec.ofNat 64 s.1).toNat = s.1 ∧ s.1 + s.2 ≤ 2 ^ 64 := by
  have := apart_spansA.1 s h
  exact ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega), this⟩

/-- A table of objects is read if each is in `spansA`. -/
theorem objs_okA {l : List (BitVec 64 × Nat)} (h : ∀ r ∈ l, ∃ s ∈ spansA, r.1 = BitVec.ofNat 64 s.1 ∧ r.2 ≤ s.2 ∧ 0 < s.2) :
    ∀ r ∈ l, NoWrap r.1 r.2 ∧ ∀ i < r.2, readA (r.1 + BitVec.ofNat 64 i) := fun r hr ↦ by
  obtain ⟨s, hs, e1, e2, e3⟩ := h r hr
  obtain ⟨n1, n2⟩ := span_noWrapA (List.mem_cons_of_mem _ hs) e3
  refine ⟨?_, fun i hi ↦ ⟨s, hs, ?_⟩⟩
  · unfold NoWrap
    rw [e1, n1]; omega
  · rw [e1]
    exact inRange_ofNat (by omega) (by omega)

theorem read_mappedA {q : BitVec 64} (h : readA q) : ((memA wt).get? q).isSome := by
  obtain ⟨s, hs, hq⟩ := h
  have hm : s ∈ (objsA wt).map fun e ↦ (e.1, e.2.1) := List.mem_cons_of_mem _ hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  have := mem_getA wt he (i := (q - BitVec.ofNat 64 e.1).toNat) hq
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this
  rw [this]; rfl

/-- The output is off what a claim reads. -/
theorem out_offA {q : BitVec 64} (h : InRange (0x3000000#64) 56 q) : ¬ readA q := fun ⟨s, hs, hq⟩ ↦ by
  have hp : 0 < s.2 := Nat.lt_of_le_of_lt (Nat.zero_le _) hq
  obtain ⟨n1, n2⟩ := span_noWrapA (List.mem_cons_of_mem _ hs) hp
  have h1 := (Sym.inRange_iff (by rw [n1]; exact n2)).1 hq
  have h2 := (Sym.inRange_iff (by decide)).1 h
  rw [n1] at h1
  have h3 : 0x3000000 + 56 ≤ s.1 ∨ s.1 + s.2 ≤ 0x3000000 := (List.pairwise_cons.1 apart_spansA.2).1 s hs
  have e : (0x3000000#64).toNat = 0x3000000 := rfl
  omega

/-- The objects of the job's memory that a claim reads. -/
theorem objs_inA : ∀ r ∈ ([(0x2000000#64, 8), (0x2010000#64, 16), (0x2020000#64, 8), (0x2030000#64, 16), (0x2040000#64, 24)] : List (BitVec 64 × Nat)),
    NoWrap r.1 r.2 ∧ ∀ i < r.2, readA (r.1 + BitVec.ofNat 64 i) := objs_okA (by decide +kernel)

theorem ent_inA : NoWrap (0x2060000#64) 24 ∧ ∀ i < 24, readA (0x2060000#64 + BitVec.ofNat 64 i) :=
  objs_okA (l := [(0x2060000#64, 24)]) (by decide +kernel) _ List.mem_cons_self

theorem slot_inA : NoWrap (0x2070000#64) 8 ∧ ∀ i < 8, readA (0x2070000#64 + BitVec.ofNat 64 i) :=
  objs_okA (l := [(0x2070000#64, 8)]) (by decide +kernel) _ List.mem_cons_self

theorem sl_inA : NoWrap (0x2050000#64) 32 ∧ ∀ i < 32, readA (0x2050000#64 + BitVec.ofNat 64 i) :=
  objs_okA (l := [(0x2050000#64, 32)]) (by decide +kernel) _ List.mem_cons_self

theorem wt_inA : NoWrap (0x2100000#64) 1536 ∧ ∀ i < 1536, readA (0x2100000#64 + BitVec.ofNat 64 i) :=
  objs_okA (l := [(0x2100000#64, 1536)]) (by decide +kernel) _ List.mem_cons_self

theorem ws_inA : ∀ p ∈ (layA wt).ws, WordAt (memA wt) (p.1 + BitVec.ofNat 64 p.2.1) 8 p.2.2 := fun p hp ↦ by
  refine words_okA wt (l := [(0x2000000#64, 0, 0x2010000), (0x2010000#64, 0, 0x2020000), (0x2010000#64, 8, 0x2030000), (0x2020000#64, 0, 0x3000000),
      (0x2030000#64, 0, 0x2040000), (0x2030000#64, 8, 0x2050000), (0x2040000#64, 8, 0x2060000), (0x2040000#64, 16, 1)])
      (by decide +kernel) p ?_
  simp only [Lay.ws, layA, List.length_singleton, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at hp
  exact hp

/-- The words of the group's entry, and its slot. -/
theorem ent_ws : WordAt (memA wt) (0x2060000#64 + BitVec.ofNat 64 0) 8 1 ∧ WordAt (memA wt) (0x2060000#64 + BitVec.ofNat 64 8) 8 0x2070000 ∧
    WordAt (memA wt) (0x2060000#64 + BitVec.ofNat 64 16) 8 1 ∧ WordAt (memA wt) (0x2070000#64 + BitVec.ofNat 64 0) 8 0 := by
  have Q : ∀ (a : BitVec 64) (o v : Nat), (∃ p ∈ wordsA, ∃ j < p.2.length, a = BitVec.ofNat 64 p.1 ∧ o = 8 * j ∧ v = p.2.getD j 0 ∧ v < 2 ^ 64) →
      WordAt (memA wt) (a + BitVec.ofNat 64 o) 8 v := fun a o v h ↦
    words_okA wt (l := [(a, o, v)]) (fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact h) (a, o, v) (List.mem_singleton.2 rfl)
  exact ⟨Q _ _ _ (by decide +kernel), Q _ _ _ (by decide +kernel), Q _ _ _ (by decide +kernel), Q _ _ _ (by decide +kernel)⟩

theorem wt_getA {i o : Nat} (hi : i < 64) (ho : o < 24) :
    (memA wt).get? (0x2100000#64 + BitVec.ofNat 64 (24 * i + o)) = some (eB ((Array.ofFn wt).getD i 0) o) := by
  refine (mem_getA wt (e := (0x2100000, 1536, fun i ↦ eB ((Array.ofFn wt).getD (i / 24) 0) (i % 24))) (List.mem_cons_of_mem _ List.mem_cons_self) (i := 24 * i + o)
    (by show _ < 1536; omega)).trans ?_
  dsimp only
  rw [show (24 * i + o) / 24 = i by omega, show (24 * i + o) % 24 = o by omega]

theorem ent0A : (layA wt).ent 0 = 0x2060000#64 := by show 0x2060000#64 + BitVec.ofNat 64 (24 * 0) = _; decide

theorem sizeA {k : Nat} : ((layA wt).wt k).size = 64 := Array.size_ofFn

/-- The window's slice. -/
theorem slices_inA : NoWrap (layA wt).wa (16 * 2) ∧ ∀ k < 2, (WordAt (memA wt) ((layA wt).wa + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 0) 8 ((layA wt).wp k).toNat ∧
    WordAt (memA wt) ((layA wt).wa + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 8) 8 ((layA wt).wt k).size) ∧
      ∀ i < 16, readA ((layA wt).wa + BitVec.ofNat 64 (16 * k) + BitVec.ofNat 64 i) := by
  refine ⟨sl_inA.1, fun k hk ↦ ?_⟩
  have Q : ∀ (o v : Nat), (∃ p ∈ wordsA, ∃ j < p.2.length, (0x2050000#64) = BitVec.ofNat 64 p.1 ∧ o = 8 * j ∧ v = p.2.getD j 0 ∧ v < 2 ^ 64) →
      WordAt (memA wt) (0x2050000#64 + BitVec.ofNat 64 o) 8 v := fun o v h ↦
    words_okA wt (l := [(0x2050000#64, o, v)]) (fun t ht ↦ by rw [List.mem_singleton.1 ht]; exact h) (0x2050000#64, o, v) (List.mem_singleton.2 rfl)
  have e : (layA wt).wa + BitVec.ofNat 64 (16 * k) = 0x2050000#64 + BitVec.ofNat 64 (16 * k) := rfl
  have e2 : ((layA wt).wp k).toNat = 0x2100000 := by show (0x2100000#64).toNat = _; decide
  rw [e, e2, sizeA, add_off, add_off]
  refine ⟨⟨Q _ _ ?_, Q _ _ ?_⟩, fun i hi ↦ by rw [add_off]; exact sl_inA.2 _ (by omega)⟩ <;>
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> decide +kernel

/-- **The job's memory.** -/
theorem lay_in : (layA wt).In readA (memA wt) where
  words := ws_inA wt
  obj := objs_inA
  map r hr i hi := read_mappedA wt ((objs_inA r hr).2 i hi)
  ent t ht := by
    obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
    rw [ent0A]
    exact ⟨(ent_ws wt).1, (ent_ws wt).2.1, (ent_ws wt).2.2.1, ent_inA⟩
  entMap t ht i hi := by
    obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
    rw [ent0A]
    exact read_mappedA wt (ent_inA.2 i hi)
  count t ht := by
    obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
    exact List.mem_cons_self
  win t ht := by
    obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
    exact Nat.lt_succ_self 1
  slices := slices_inA wt
  slots t ht := by
    obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
    refine ⟨slot_inA.1, fun c hc ↦ ?_⟩
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    exact ⟨(ent_ws wt).2.2.2, fun i hi ↦ by rw [add_off, Nat.mul_zero, Nat.zero_add]; exact slot_inA.2 i hi⟩
  fit t ht c hc := by
    obtain rfl : t = 0 := Nat.lt_one_iff.1 ht
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
    rw [sizeA]
    exact Nat.le_refl 64
  wt k hk := by
    rw [sizeA]
    exact ⟨wt_inA.1, fun i hi o ho ↦ ⟨wt_getA wt hi ho, wt_inA.2 _ (by omega)⟩⟩

section
attribute [local instance] hostA

theorem job_inA (rt : Runtime) (k : Nat) {job : Job} (hd : job.data = 0x2000000#64) (he : job.entry = Host.addrOf (k + 0)) (ht : job.tasks = 1) :
    JobIn k (layA wt) rt (216 + newStack rt.budget) rt.budget readA job (fun q ↦ readA q ∨ InRange (0x3000000#64) 56 q) (memA wt) := by
  have t0 : ∀ {t : Nat}, t < (layA wt).gs.length → t = 0 := fun h ↦ Nat.lt_one_iff.1 h
  have e0 : (layA wt).outA 0 = 0x3000000#64 := by show 0x3000000#64 + BitVec.ofNat 64 (56 * 0) = _; decide
  exact {
    data := hd, entry := he, tasks := ht, room := Nat.le_refl _, budget := Nat.le_refl _, lay := lay_in wt
    outNw := by show NoWrap (0x3000000#64) (56 * 1); unfold NoWrap; decide
    read := fun q hq ↦ ⟨.inl hq, fun t ht hs ↦ by obtain rfl := t0 ht; rw [e0] at hs; exact out_offA hs hq⟩
    out := fun t ht q hs ↦ by
      obtain rfl := t0 ht
      rw [e0] at hs
      refine ⟨.inr hs, fun ⟨l, hl, _, hq⟩ ↦ ?_⟩
      have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labelsA ∧ idxAddr labelsA (gotLabel l) < 0x2000000 := by decide +kernel
      obtain ⟨h1, h2⟩ := hc l hl
      have e : gotAddr l = BitVec.ofNat 64 (idxAddr labelsA (gotLabel l)) := place_data bytesA countA ownA apartA h1
      have e' : (BitVec.ofNat 64 (idxAddr labelsA (gotLabel l))).toNat = idxAddr labelsA (gotLabel l) := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
      rw [e] at hq
      have h3 := (Sym.inRange_iff (by rw [e']; omega)).1 hq
      have h4 := (Sym.inRange_iff (by decide)).1 hs
      rw [e'] at h3
      have e0 : (0x3000000#64).toNat = 0x3000000 := rfl
      omega }

/-- **The premises of `folds_dispatch` on the job hold together**, for every runtime and all weights of one slot, on a host that has the code. -/
theorem folds_premises_sat (rt : Runtime) : ∃ (h : Host) (k kn : Nat) (y : Lay 2) (S S' : Nat) (R : BitVec 64 → Prop) (job : Job) (J : BitVec 64 → Prop) (e : DataMem),
    @NativeRustcX64.Placed h OpenStepSumsClosure02.code k ∧ @NativeRustcX64.Placed h Field.BitFoldNew.code kn ∧ @JobIn 2 h k y rt S S' R job J e ∧
      y.wt 1 = Array.ofFn wt ∧ y.win 0 = 1 ∧ job.tasks = 1 := by
  obtain ⟨k, hk⟩ := place_placed bytesA countA ownA apartA (f := fnA) List.mem_cons_self
  obtain ⟨kn, hkn⟩ := place_placed bytesA countA ownA apartA (f := fnB) (List.mem_cons_of_mem _ List.mem_cons_self)
  exact ⟨hostA, k, kn, layA wt, _, rt.budget, _, { data := 0x2000000#64, vtable := 0, entry := Host.addrOf (k + 0), tasks := 1 }, _, memA wt, hk, hkn,
    job_inA wt rt k rfl rfl rfl, rfl, rfl, rfl⟩

#guard_axioms folds_premises_sat

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFolds2.Sat
