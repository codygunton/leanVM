module

public import ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Spec
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat
public import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# `mu_at`'s precondition holds (x86-64)

`mu_premises_sat`: for a budget `S` there are a host that has `mu_at`'s code, a runtime, a state of it, a value `s` and a machine in which `MuAtPre` holds. The runtime is the trivial one
(its invariant says that no thread is named), the state owns nothing and has no live block; the memory has the runtime's thirteen GOT slots, the two constants that `powers` reads,
`RMFE`'s first `2112` bytes with `emb` in them, `out`, `s` (zero) and a stack. The host and the memory are made up. They show that the conjuncts of `MuAtPre` do not
contradict each other, and give no premise to any caller.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat (put put_get wbs)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)
open ProverX64V3Clmul.Field.Powers
open ProverX64V3Clmul.KeccakGkr

@[expose] public section

/-! ## The host -/

theorem okM : fnOk muAtLabel ".LProtocolMuAt" 1000003 32768 ProtocolMuAt.code = true := by decide +kernel

/-- The function's code, as a function of the host. -/
def fnM : Fn := ⟨muAtLabel, ".LProtocolMuAt", 1000003, 32768, _, okM⟩

/-- The data labels: the runtime's GOT slots, the constants `powers` reads, `RMFE`. -/
def labelsM : List Label := runtimeSyms.map gotLabel ++ [oneLabel, spillLabel, rmfeLabel]

theorem bytesM : bytes (joined [fnM]) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes [fnM]) (by decide +kernel)
theorem countM : labelsM.length ≤ 2 ^ 20 := by decide +kernel
theorem ownM : ([fnM].flatMap (·.own)).Nodup := by decide +kernel
theorem apartM : ∀ l ∈ labelsM, ownOf l ∉ [fnM].flatMap (·.own) := by decide +kernel

@[instance_reducible] def hostM : Host := placeHost [fnM] labelsM bytesM countM

/-! ## The memory -/

/-- Objects: address, length, bytes. `gv i` is the value of the `i`-th GOT slot. -/
def objsM (gv : Nat → Nat) : List (Nat × Nat × (Nat → UInt8)) :=
  (List.range 13).map (fun i ↦ (0x1000000 + 0x4000 * i, 8, wbs [gv i])) ++
  [(0x1034000, 4, wbs [1]), (0x1038000, 16, fun i ↦ spillBytes.getD i 0),
    (0x103c000, rmfeBytes, fun i ↦ if 2048 ≤ i then embBytes.getD (i - 2048) 0 else 0),
    (0x2000000, 384, wbs []), (0x2100000, 24, wbs []), (0x8000000, 0x2000000, wbs [])]

def memM (gv : Nat → Nat) : DataMem := put (objsM gv)

/-- The machine at the call: RSP in the stack's object, `8` modulo `16`; `out` in RDI, `&s` in RSI. -/
def machM (gv : Nat → Nat) : MachineData :=
  { regs := { rsp := 0x9000008, rdi := 0x2000000, rsi := 0x2100000 }, dmem := memM gv, fsBase := 0 }

end

public section

theorem objs_apartM (gv : Nat → Nat) : SlotSlices.Sat.Apart ((objsM gv).map fun e ↦ (e.1, e.2.1)) := by
  rw [show (objsM gv).map (fun e ↦ (e.1, e.2.1)) = (objsM 0).map fun e ↦ (e.1, e.2.1) from rfl]
  unfold SlotSlices.Sat.Apart
  decide +kernel

section
variable {gv : Nat → Nat}

theorem get_M {p : Nat × Nat × (Nat → UInt8)} (hp : p ∈ objsM gv) {i : Nat} (hi : i < p.2.1) :
    (memM gv).get? (BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = some (p.2.2 i) :=
  put_get _ (objs_apartM gv) p hp i hi

/-- An object of the memory is data memory. -/
theorem map_M {a n : Nat} {f : Nat → UInt8} (h : (a, n, f) ∈ objsM gv) : Mapped (memM gv) (BitVec.ofNat 64 a) n :=
  fun i hi ↦ by rw [get_M h hi]; rfl

end

section
attribute [local instance] hostM

theorem addr_got : ∀ l ∈ runtimeSyms, ∃ i < 13, runtimeSyms.getD i "" = l ∧ gotAddr l = BitVec.ofNat 64 (0x1000000 + 0x4000 * i) := fun l hl ↦ by
  have h : ∀ l ∈ runtimeSyms, gotLabel l ∈ labelsM ∧ ∃ i < 13, runtimeSyms.getD i "" = l ∧ idxAddr labelsM (gotLabel l) = 0x1000000 + 0x4000 * i := by decide +kernel
  obtain ⟨h1, i, hi, h2, h3⟩ := h l hl
  exact ⟨i, hi, h2, (place_data bytesM countM ownM apartM h1).trans (by rw [h3])⟩

theorem addr_one : addrOf oneLabel = BitVec.ofNat 64 0x1034000 := by
  have h : oneLabel ∈ labelsM ∧ idxAddr labelsM oneLabel = 0x1034000 := by decide +kernel
  exact (place_data bytesM countM ownM apartM h.1).trans (by rw [h.2])

theorem addr_spill : addrOf spillLabel = BitVec.ofNat 64 0x1038000 := by
  have h : spillLabel ∈ labelsM ∧ idxAddr labelsM spillLabel = 0x1038000 := by decide +kernel
  exact (place_data bytesM countM ownM apartM h.1).trans (by rw [h.2])

theorem addr_rmfe : addrOf rmfeLabel = BitVec.ofNat 64 0x103c000 := by
  have h : rmfeLabel ∈ labelsM ∧ idxAddr labelsM rmfeLabel = 0x103c000 := by decide +kernel
  exact (place_data bytesM countM ownM apartM h.1).trans (by rw [h.2])

/-- The runtime whose invariant says that no thread is named. -/
def rtM : Runtime where
  budget := 0
  current := 0
  pre _ := True
  Inv σ _ := ∀ i, σ.tls i = 0
  inv_frame _ _ _ h _ := h
  inv_rec _ _ h i _ hi := absurd (h i) hi
  inv_tls _ _ _ h _ i hi _ := absurd (h i) hi

/-- The state: the runtime owns nothing, no block is live, no thread is named. -/
def σM : RtState := ⟨fun _ ↦ False, [], fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0⟩

/-- The value of the `i`-th GOT slot: the function's address. -/
@[expose] def gvM (i : Nat) : Nat := (Kraken.label! (runtimeSyms.getD i "")).toBitVec.toNat

theorem num {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

theorem rsp_M : rspOf (machM gvM) = 0x9000008#64 := rfl

theorem low_M {n : Nat} (hn : n ≤ 0x800000 + 600) : (rspOf (machM gvM) - BitVec.ofNat 64 n).toNat = 0x9000008 - n := by
  rw [rsp_M, BitVec.toNat_sub, BitVec.toNat_ofNat, show (0x9000008#64).toNat = 0x9000008 from rfl]; omega

theorem rdi_M : reg (machM gvM) .rdi = 0x2000000#64 := rfl
theorem rsi_M : reg (machM gvM) .rsi = 0x2100000#64 := rfl

/-- An object below the stack is an area of the precondition. -/
theorem area_M {S a n : Nat} {f : Nat → UInt8} (hS : S ≤ 0x800000) (h : (a, n, f) ∈ objsM gvM) (hb : a + n ≤ 0x4000000) :
    Area (S + muFrame) σM (machM gvM) (BitVec.ofNat 64 a) n := by
  have hn : a + n < 2 ^ 64 := by omega
  refine ⟨map_M h, ?_, ?_, fun _ _ ↦ id⟩
  · unfold NoWrap; rw [num (by omega)]; omega
  · unfold Apart
    refine .inr ?_
    rw [low_M (by unfold muFrame powersFrame; omega), num (by omega)]
    unfold muFrame powersFrame; omega

theorem word_M {i : Nat} (hi : i < 13) : WordAt (memM gvM) (BitVec.ofNat 64 (0x1000000 + 0x4000 * i)) 8 (gvM i) := by
  have hv : gvM i < 2 ^ 64 := BitVec.isLt _
  refine wordAt_of_digits (by norm_num; exact hv) fun k hk ↦ ?_
  have hm : (0x1000000 + 0x4000 * i, 8, wbs [gvM i]) ∈ objsM gvM :=
    List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  have h := get_M hm (i := k) hk
  dsimp only at h
  rw [h]
  unfold wbs
  rw [show k / 8 = 0 by omega, show k % 8 = k by omega]
  rfl

theorem slot_M : ∀ l ∈ runtimeSyms, WordAt (memM gvM) (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧ NoWrap (gotAddr l) 8 := fun l hl ↦ by
  obtain ⟨j, hj, e1, e2⟩ := addr_got l hl
  rw [e2]
  refine ⟨?_, by unfold NoWrap; rw [num (by omega)]; omega⟩
  have := word_M (i := j) hj
  unfold gvM at this
  rwa [e1] at this

theorem ap_got : ∀ l ∈ runtimeSyms, ∀ l' ∈ runtimeSyms, l ≠ l' → Apart (gotAddr l) 8 (gotAddr l') 8 := fun l hl l' hl' hne ↦ by
  obtain ⟨j, hj, e1, e2⟩ := addr_got l hl
  obtain ⟨j', hj', e1', e2'⟩ := addr_got l' hl'
  have : j ≠ j' := fun h ↦ hne (by rw [← e1, ← e1', h])
  rw [e2, e2']
  unfold Apart
  rw [num (by omega), num (by omega)]
  omega

theorem rt_M {S : Nat} (hS : S ≤ 0x800000) : RtPre rtM (S + muFrame + powersFrame) σM (machM gvM) := by
  have hF : S + muFrame + powersFrame = S + 592 := by unfold muFrame powersFrame; omega
  refine ⟨⟨?_, ?_, fun i hi ↦ ?_⟩, fun _ ↦ rfl, ⟨fun b hb ↦ absurd hb List.not_mem_nil, List.Pairwise.nil,
    fun b hb ↦ absurd hb List.not_mem_nil⟩, fun _ _ h ↦ h, ⟨fun l hl ↦ ⟨(slot_M l hl).1, (slot_M l hl).2, fun _ _ h ↦ h⟩,
    fun b hb ↦ absurd hb List.not_mem_nil, (by decide : runtimeSyms.Nodup).pairwise_of_forall_ne ap_got⟩, fun l hl i hi h ↦ ?_⟩
  · rw [rsp_M, hF]; show S + 592 ≤ 0x9000008; omega
  · rw [rsp_M]; decide
  · have e : rspOf (machM gvM) - BitVec.ofNat 64 (S + muFrame + powersFrame) + BitVec.ofNat 64 i =
        BitVec.ofNat 64 0x8000000 + BitVec.ofNat 64 (0x1000008 - (S + 592) + i) := by
      refine BitVec.eq_of_toNat_eq ?_
      rw [Sym.toNat_add_ofNat _ _ (by rw [low_M (by omega)]; omega), low_M (by omega), Sym.toNat_add_ofNat _ _ (by rw [num (by decide)]; omega), num (by decide)]
      omega
    rw [e]
    exact map_M (gv := gvM) (a := 0x8000000) (n := 0x2000000) (f := wbs []) (by simp [objsM]) _ (by rw [hF] at hi; omega)
  · obtain ⟨j, hj, e1, e2⟩ := addr_got l hl
    rw [e2] at h
    unfold scratchRet at h
    rw [← BitVec.ofNat_add, Sym.inRange_iff (by rw [low_M (by omega)]; omega), low_M (by omega), num (by omega)] at h
    omega

theorem zero_M {o : Nat} (ho : o + 8 ≤ 24) : KeccakF.WordAt (memM gvM) (0x2100000#64 + BitVec.ofNat 64 o) 0 := fun i hi ↦ by
  have hi' : i < 8 := hi
  rw [add_off]
  have hm : (0x2100000, 24, wbs []) ∈ objsM gvM := by simp [objsM]
  refine (get_M hm (i := o + i) (by show o + i < 24; omega)).trans ?_
  dsimp only
  rw [show wbs [] (o + i) = 0 by simp [wbs]]
  interval_cases i <;> rfl

theorem bytes_M {a n : Nat} {f : Nat → UInt8} {bs : List UInt8} (hm : (a, n, f) ∈ objsM gvM) (hl : bs.length ≤ n)
    (hf : ∀ i (h : i < bs.length), f i = bs[i]) : BytesAt (memM gvM) (BitVec.ofNat 64 a) bs := fun i h ↦
  (get_M hm (by show i < n; omega)).trans (by dsimp only; rw [hf i h])

theorem pre_M {S : Nat} (hS : S ≤ 0x800000) : MuAtPre rtM S σM ⟨0, 0, 0⟩ (machM gvM) := by
  have hF : S + muFrame + powersFrame = S + 592 := by unfold muFrame powersFrame; omega
  have o1 : (0x1034000, 4, wbs [1]) ∈ objsM gvM := by simp [objsM]
  have o2 : (0x1038000, 16, fun i ↦ spillBytes.getD i 0) ∈ objsM gvM := by simp [objsM]
  have o3 : (0x103c000, rmfeBytes, fun i ↦ if 2048 ≤ i then embBytes.getD (i - 2048) 0 else 0) ∈ objsM gvM := by simp [objsM]
  have o4 : (0x2000000, 384, wbs []) ∈ objsM gvM := by simp [objsM]
  have o5 : (0x2100000, 24, wbs []) ∈ objsM gvM := by simp [objsM]
  have embLen : embBytes.length = 64 := by decide +kernel
  refine ⟨rt_M hS, rfl, by rw [rsp_M]; rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun l hl ↦ ⟨?_, (slot_M l (by simp [gotSyms] at hl; rcases hl with rfl | rfl <;> decide)).2, ?_, fun a ha ↦ absurd ha List.not_mem_nil⟩, ?_⟩
    · have hl' : l ∈ runtimeSyms := by simp [gotSyms] at hl; rcases hl with rfl | rfl <;> decide
      exact ProverAsm.Runtime.bytesAt_of_word (slot_M l hl').1
    · have hl' : l ∈ runtimeSyms := by simp [gotSyms] at hl; rcases hl with rfl | rfl <;> decide
      obtain ⟨j, hj, e1, e2⟩ := addr_got l hl'
      rw [e2, hF]
      unfold Apart
      refine .inl ?_
      rw [num (by omega), low_M (by omega)]
      omega
    · exact (by decide : gotSyms.Nodup).pairwise_of_forall_ne fun l hl l' hl' hne ↦
        ap_got l (by simp [gotSyms] at hl; rcases hl with rfl | rfl <;> decide) l' (by simp [gotSyms] at hl'; rcases hl' with rfl | rfl <;> decide) hne
  · rw [rdi_M]; exact area_M hS o4 (by decide)
  · rw [rdi_M]
    intro l hl i hi h
    obtain ⟨j, hj, e1, e2⟩ := addr_got l hl
    rw [e2, ← BitVec.ofNat_add, Sym.inRange_iff (by decide)] at h
    rw [show (0x2000000#64).toNat = 0x2000000 from rfl, num (by omega)] at h
    omega
  · rw [rsi_M]; exact area_M hS o5 (by decide)
  · rw [rsi_M]; exact ⟨zero_M (o := 0) (by decide), zero_M (o := 8) (by decide), zero_M (o := 16) (by decide)⟩
  · rw [addr_one]; exact area_M hS o1 (by decide)
  · rw [addr_one]; exact bytes_M o1 (by decide) fun i h ↦ by have : i < 4 := h; interval_cases i <;> rfl
  · rw [addr_spill]; exact area_M hS o2 (by decide)
  · rw [addr_spill]; exact bytes_M o2 (by decide) fun i h ↦ by simp [List.getElem?_eq_getElem h]
  · rw [addr_spill, num (by decide)]
  · rw [addr_rmfe]; exact area_M hS o3 (by unfold rmfeBytes; decide)
  · rw [addr_rmfe]
    intro i h
    have hi : i < 64 := by omega
    rw [show BitVec.ofNat 64 0x103c000 + 2048#64 + BitVec.ofNat 64 i = BitVec.ofNat 64 0x103c000 + BitVec.ofNat 64 (2048 + i) by
      rw [BitVec.add_assoc, show (2048#64) = BitVec.ofNat 64 2048 from rfl, ← BitVec.ofNat_add]]
    refine (get_M o3 (i := 2048 + i) (by show 2048 + i < rmfeBytes; unfold rmfeBytes; omega)).trans ?_
    simp [List.getElem?_eq_getElem h]
  · rw [rdi_M, rsi_M]; unfold Apart; exact .inl (by decide)
  · rw [rdi_M, addr_one]; unfold Apart; refine .inr ?_; rw [num (by decide)]; decide
  · rw [rdi_M, addr_spill]; unfold Apart; refine .inr ?_; rw [num (by decide)]; decide
  · rw [rdi_M, addr_rmfe]; unfold Apart; refine .inr ?_; rw [num (by decide)]; unfold rmfeBytes; decide

/-- **`MuAtPre` holds** for a budget `S` of at most `2 ^ 23` bytes: a host with `mu_at`'s code placed, a runtime, a state of it, `s` and a machine. -/
theorem mu_premises_sat {S : Nat} (hS : S ≤ 0x800000) :
    ∃ (h : Host) (k : Nat) (rt : Runtime) (σ : RtState) (s : F192) (m : MachineData),
      @NativeRustcX64.Placed h ProtocolMuAt.code k ∧ @MuAtPre (@instLabelsOfHost h) rt S σ s m := by
  obtain ⟨k, hk⟩ := place_placed bytesM countM ownM apartM (f := fnM) List.mem_cons_self
  exact ⟨hostM, k, rtM, σM, ⟨0, 0, 0⟩, machM gvM, hk, pre_M hS⟩

#guard_axioms mu_premises_sat

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.MuAt.Sat
