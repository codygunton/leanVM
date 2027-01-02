module

public import ProverAsm.Bus.X64.Table.Small.Row
public import ProverAsm.Bus.X64.Table.Jobs.FoldMem
public import ProverAsm.Contract.Bus.Callees
import ProverAsm.Heavy

/-!
# What `message_small` finds

`Dt`: the addresses and values of a call. `Inp`: what the function reads, as words of the entry's memory. `inp_of`: the contract's precondition gives both.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 (messageSmallAVtableLabel messageSmallBVtableLabel messageSmallCVtableLabel tableVtables)
open ProverAsm.Contract.Bus.Callees
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (limb)
open ProverAsm.Bus.X64.Table.Fold

@[expose] public section

/-- **A call's addresses and values**: the width `w = 1 + 2 m`, `half`, `eqr`'s length, `at_one`; the state, `eqr` and the summand; their elements, and the summand's constant. -/
structure Dt where
  w : Nat
  m : Nat
  half : Nat
  nE : Nat
  one : Bool
  ST : BitVec 64
  EQ : BitVec 64
  F : BitVec 64
  sF : Nat → Nat → F192
  eF : Nat → F192
  kc : F192

/-- The two argument words. -/
def argA (m0 : MachineData) : BitVec 64 := rspOf m0 + 8#64

/-- The call slot of a vtable. -/
def slotA [Kraken.Labels] (vt : Label) : BitVec 64 := (Kraken.label! vt).toBitVec + 40#64

/-- **What the function finds** at its entry `m0`. -/
structure Inp [Kraken.Labels] (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) : Prop where
  hw : y.w = 1 + 2 * y.m
  wLt : 192 * y.w < 2 ^ 64
  rdi : reg m0 .rdi = Q
  rsi : reg m0 .rsi = y.F
  rdx : reg m0 .rdx = y.ST
  rcx : reg m0 .rcx = BitVec.ofNat 64 y.w
  r8 : reg m0 .r8 = y.EQ
  r9 : reg m0 .r9 = BitVec.ofNat 64 y.nE
  nLt : y.nE < 2 ^ 64
  h4 : y.half ≤ 4
  hE : y.half ≤ y.nE
  args : SObj S σ0 m0 Q (argA m0) 16
  vH : WAt m0.dmem (argA m0) 0 (BitVec.ofNat 64 y.half)
  vO : m0.dmem.get? (argA m0 + 8#64) = some (if y.one then 1 else 0)
  st : SObj S σ0 m0 Q y.ST (192 * y.w)
  vS : ∀ c < y.w, VecW m0.dmem (off y.ST (192 * c)) (y.sF c)
  eW : NoWrap y.EQ (24 * y.nE)
  eS : ∀ i < 24 * y.nE, (cx S σ0 m0 Q [] m0.dmem).R (y.EQ + BitVec.ofNat 64 i)
  vE : Scs m0.dmem y.EQ y.nE y.eF
  fm : SObj S σ0 m0 Q y.F 96
  vK : ∀ c < 3, WAt m0.dmem (off y.F 72) (8 * c) (limb y.kc c)
  tb : TblAt smallTbl (cx S σ0 m0 Q [] m0.dmem)
  vA : SObj S σ0 m0 Q (slotA messageSmallAVtableLabel) 8 ∧ WAt m0.dmem (slotA messageSmallAVtableLabel) 0
    (Kraken.label! "_RNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_smalls0_00B7_").toBitVec
  vB : SObj S σ0 m0 Q (slotA messageSmallBVtableLabel) 8 ∧ WAt m0.dmem (slotA messageSmallBVtableLabel) 0
    (Kraken.label! "_RNCNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_smalls1_00B7_").toBitVec
  vC : SObj S σ0 m0 Q (slotA messageSmallCVtableLabel) 8 ∧ WAt m0.dmem (slotA messageSmallCVtableLabel) 0
    (Kraken.label! "_RNCNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul14table_sumcheck13message_smalls2_0B5_").toBitVec

/-- The values are the contract's. -/
structure Vals (y : Dt) (s : ProverAsm.Model.Table.Summand) (state : ProverAsm.Model.Table.State) (eqr : List E) (half : Nat) (one : Bool) : Prop where
  w : y.w = s.width
  half : y.half = half
  nE : y.nE = eqr.length
  one : y.one = one
  st : ∀ c < y.w, ∀ l < 8, (y.sF c l).toE = state c l
  eq : ∀ i (h : i < eqr.length), (y.eF i).toE = eqr[i]
  k : y.kc.toE = s.constant

end

public section

/-- A byte that a predicate of memory needs is one that it depends on. -/
theorem dep {m : DataMem} {inputs : BitVec 64 → Prop} {P : DataMem → Prop} (hP : ∀ d, (∀ p, inputs p → d.get? p = m.get? p) → P d) {a : BitVec 64} (h : ∀ d, P d → (d.get? a).isSome) : inputs a := by
  by_contra hn
  have h1 := h (m.erase a) (hP _ fun p hp ↦ ?_)
  · rw [show (m.erase a).get? a = (m.erase a)[a]? from rfl, Std.ExtHashMap.getElem?_erase_self] at h1
    cases h1
  · have : ¬ a = p := fun e ↦ hn (e ▸ hp)
    show (m.erase a)[p]? = m[p]?
    rw [Std.ExtHashMap.getElem?_erase]
    simp [this]

theorem bytes_some {d : DataMem} {a : BitVec 64} {xs : List UInt8} (h : BytesAt d a xs) {i : Nat} (hi : i < xs.length) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  rw [h i hi]
  rfl

theorem usize_some {d : DataMem} {a : BitVec 64} {n : Nat} (h : UsizeAt d a n) {i : Nat} (hi : i < 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome :=
  bytes_some h.2 (by simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi)

theorem vec_some {d : DataMem} {a p : BitVec 64} {n : Nat} (h : VecAt d a p n) {i : Nat} (hi : i < 24) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  obtain ⟨cap, h1, h2, h3, -⟩ := h
  have e : ∀ o, o ≤ i → a + BitVec.ofNat 64 i = off a o + BitVec.ofNat 64 (i - o) := fun o ho ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rcases Nat.lt_or_ge i 8 with h8 | h8
  · exact usize_some h1 h8
  rcases Nat.lt_or_ge i 16 with h16 | h16
  · rw [e 8 h8]
    exact usize_some h2 (by omega)
  · rw [e 16 h16]
    exact usize_some h3 (by omega)

theorem vecW_some {d : DataMem} {a : BitVec 64} {f : Nat → F192} (h : VecW d a f) {i : Nat} (hi : i < 192) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have h1 := h (4 * (i / 96) + i % 32 / 8) (by omega) (i % 96 / 32) (by omega) (i % 8) (by omega)
  have e : vecO (4 * (i / 96) + i % 32 / 8) (i % 96 / 32) + i % 8 = i := by unfold vecO; omega
  rw [e] at h1
  rw [h1]
  rfl

theorem scs_some {d : DataMem} {a : BitVec 64} {n : Nat} {f : Nat → F192} (h : Scs d a n f) {i : Nat} (hi : i < 24 * n) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have h1 := h (i / 24) (by omega) (i % 24 / 8) (by omega) (i % 8) (by omega)
  rw [show 24 * (i / 24) + 8 * (i % 24 / 8) + i % 8 = i by omega] at h1
  rw [h1]
  rfl

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {s : ProverAsm.Model.Table.Summand} {state : ProverAsm.Model.Table.State} {eqr : List E} {half : Nat} {one : Bool}
  {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- **The precondition, in words.** -/
theorem inp_of (hS : 1440 ≤ S) (h : MessageSmallPre rt S σ s state eqr half one inputs m0) : ∃ y : Dt, Entry rt S σ m0 (reg m0 .rdi) ∧ Inp S σ m0 (reg m0 .rdi) y ∧ Vals y s state eqr half one := by
  obtain ⟨hcr, hpre, hQm, ⟨hsum, hst, heq⟩, hdep, hcx, hnS, hnF, hr9, hH, hh4, hhE, hone, hAm, htab, hvt, hreg, hro, hin⟩ := h
  obtain ⟨⟨hQ1, hA1⟩, -⟩ : ((∀ r ∈ [(reg m0 .rdi, 48)], _) ∧ (∀ r ∈ [(off (rspOf m0) 8, 16)], _)) ∧ True := ⟨⟨fun r hr ↦ hreg.1 r (by
    rw [List.mem_singleton.1 hr]; simp), fun r hr ↦ hreg.1 r (by rw [List.mem_singleton.1 hr]; simp)⟩, trivial⟩
  have hQ := hQ1 _ (List.mem_singleton_self _)
  have hA := hA1 _ (List.mem_singleton_self _)
  have hap : Apart (reg m0 .rdi) 48 (off (rspOf m0) 8) 16 := (List.pairwise_cons.1 hreg.2).1 _ (List.mem_singleton_self _)
  have hB := hpre.1
  have stk : ∀ {a : BitVec 64} {n : Nat}, OffStack m0 S a n → ∀ i < n, ¬ scratchRet m0 S (a + BitVec.ofNat 64 i) := fun {a n} ho i hi hs ↦ by
    have h1 := ho.1; have h2 := ho.2
    have h3 := (ProverX64V3Clmul.KeccakGkr.scratchRet_iff hB.1 hB.2.1).1 hs
    have h4 : (a + BitVec.ofNat 64 i).toNat = a.toNat + i := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h1 hi
    have h5 : (rspOf m0 - BitVec.ofNat 64 S).toNat = (rspOf m0).toNat - S := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hB.1
    unfold Apart at h2
    omega
  have hEn : Entry rt S σ m0 (reg m0 .rdi) := by
    refine ⟨hpre, hcr, hS, hQ.1.1, fun a ha ↦ ?_, hQ.2.2⟩
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
    exact ⟨⟨hQm i hi, hQ.2.1 i hi⟩, stk hQ.1 i hi⟩
  -- the bytes that the code only reads
  have ro : ∀ {a : BitVec 64}, inputs a → (m0.dmem.get? a).isSome → (cx S σ m0 (reg m0 .rdi) [] m0.dmem).R a := fun hi hm ↦ by
    have := hin _ hi
    exact ⟨⟨hm, this.1⟩, this.2.1, this.2.2⟩
  choose sF hsF using fun c ↦ show ∃ f, c < s.width → VecW m0.dmem (off (reg m0 .rdx) (192 * c)) f ∧ ∀ l < 8, (f l).toE = state c l by
    by_cases hc : c < s.width
    · obtain ⟨f, hf⟩ := x8At_iff.1 (hst c hc)
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ ↦ ⟨0, 0, 0⟩, fun h ↦ absurd h hc⟩
  obtain ⟨eF, heF⟩ := esAt_limbs heq
  have hk1 : EsAt m0.dmem (off (reg m0 .rsi) 72) [s.constant] := by
    refine ⟨?_, by simpa using hsum.2.2.2⟩
    have e : (off (reg m0 .rsi) 72).toNat = _ := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hnF (i := 72) (by decide)
    unfold NoWrap at hnF ⊢
    rw [e]
    simp only [List.length_singleton]
    omega
  obtain ⟨kF, hkF⟩ := esAt_limbs hk1
  have len3 : ∀ v : LeanVM.Parameters.E, v.toBytes.length = 24 := ProverAsm.Bus.X64.LayoutTables.E_toBytes_length
  have iSt : ∀ i < 192 * s.width, inputs (reg m0 .rdx + BitVec.ofNat 64 i) := fun i hi ↦ dep hdep fun d hd ↦ by
    obtain ⟨f, hf, -⟩ := x8At_iff.1 (hd.2.1 (i / 192) (by omega))
    have := vecW_some hf (i := i % 192) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 192 * (i / 192) + i % 192 = i by omega] at this
  have iEq : ∀ i < 24 * eqr.length, inputs (reg m0 .r8 + BitVec.ofNat 64 i) := fun i hi ↦ dep hdep fun d hd ↦ by
    obtain ⟨f, hf⟩ := esAt_limbs hd.2.2
    exact scs_some (fun i hi c hc ↦ (hf i hi).1 c hc) hi
  have sF' : ∀ {d : DataMem}, SummandAt d (reg m0 .rsi) s → ∀ i < 96, (d.get? (reg m0 .rsi + BitVec.ofNat 64 i)).isSome := fun {d} hd i hi ↦ by
    obtain ⟨⟨p1, h1, -⟩, ⟨p2, h2, -⟩, ⟨p3, h3, -⟩, h4⟩ := hd
    have e : ∀ o, o ≤ i → reg m0 .rsi + BitVec.ofNat 64 i = off (reg m0 .rsi) o + BitVec.ofNat 64 (i - o) := fun o ho ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    rcases Nat.lt_or_ge i 24 with h | h
    · exact vec_some h1 h
    rcases Nat.lt_or_ge i 48 with h' | h'
    · rw [e 24 h]; exact vec_some h2 (by omega)
    rcases Nat.lt_or_ge i 72 with h'' | h''
    · rw [e 48 h']; exact vec_some h3 (by omega)
    · rw [e 72 h'']; exact bytes_some h4 (by rw [len3]; omega)
  have iF : ∀ i < 96, inputs (reg m0 .rsi + BitVec.ofNat 64 i) := fun i hi ↦ dep hdep fun d hd ↦ sF' hd.1 i hi
  have t1 := htab (".LCPI357_0", reduceNibbles ++ reduceNibbles) (by simp [messageSmallTables])
  have tl : (reduceNibbles ++ reduceNibbles).length = 32 := by decide
  have ta : (Kraken.label! smallTbl).toBitVec.toNat % 32 = 0 := by
    have := t1.2
    rwa [show tableAlign ".LCPI357_0" = 32 by decide +kernel] at this
  have tb : TblAt smallTbl (cx S σ m0 (reg m0 .rdi) [] m0.dmem) := by
    refine ⟨⟨?_, by decide, fun i hi ↦ ro (hro _ ⟨((Kraken.label! smallTbl).toBitVec, 32), ?_, ProverAsm.Runtime.inRange_add hi⟩) (bytes_some t1.1 (by rw [tl]; exact hi))⟩, ta, t1.1⟩
    · have := (Kraken.label! smallTbl).toBitVec.isLt
      unfold NoWrap
      omega
    · refine List.mem_append_left _ ?_
      simp [messageSmallTables, tableRegions, smallTbl, tl]
  have vt : ∀ v ∈ messageSmallVtables, SObj S σ m0 (reg m0 .rdi) (slotA v.1) 8 ∧ WAt m0.dmem (slotA v.1) 0 (Kraken.label! v.2).toBitVec := fun v hv ↦ by
    obtain ⟨h1, h2⟩ := hvt v hv
    have e : (slotA v.1).toNat = _ := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off h2 (i := 40) (by decide)
    have h3 : WordAt m0.dmem (off (slotA v.1) 0) 8 (Kraken.label! v.2).toBitVec.toNat := by rw [off, BitVec.add_zero]; exact h1
    refine ⟨⟨?_, by decide, fun i hi ↦ ro (hro _ ⟨(addrOf v.1, 48), List.mem_append_right _ ?_, ?_⟩) (h1.1 i hi)⟩, by
      have := wAt_of_wordAt h3; rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this⟩
    · unfold NoWrap at h2 ⊢
      rw [e]
      have : (addrOf v.1).toNat + (40 + 8) ≤ 2 ^ 64 := h2
      have : (addrOf v.1).toNat = (Kraken.label! v.1).toBitVec.toNat := rfl
      omega
    · exact List.mem_map.2 ⟨(v.1, 48), List.mem_map.2 ⟨v, hv, rfl⟩, rfl⟩
    · have : slotA v.1 + BitVec.ofNat 64 i = addrOf v.1 + BitVec.ofNat 64 (40 + i) := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]; rfl
      rw [this]
      exact ProverAsm.Runtime.inRange_add (by omega)
  have mapA : ∀ i < 16, (m0.dmem.get? (argA m0 + BitVec.ofNat 64 i)).isSome := hAm
  have eH : WAt m0.dmem (argA m0) 0 (BitVec.ofNat 64 half) := wAt_of_wordAt (d := m0.dmem) (a := argA m0) (o := 0) (v := half) ⟨fun i hi ↦ by
    rw [off, BitVec.add_zero]; exact mapA i (by omega), by rw [off, BitVec.add_zero]; exact hH⟩
  have eO : m0.dmem.get? (argA m0 + 8#64) = some (if one then 1 else 0) := by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (mapA 8 (by decide))
    have hW : WordAt m0.dmem (off (argA m0) 8) 8 (stackArg m0 2) := ⟨fun i hi ↦ by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact mapA (8 + i) (by omega), by
      have : off (argA m0) 8 = off (rspOf m0) (8 * 2) := by rw [off, off, argA, BitVec.add_assoc]; rfl
      rw [this]; rfl⟩
    have h1 := wAt_of_wordAt hW 0 (by decide)
    refine h1.trans (congrArg some (UInt8.toNat_inj.1 ?_))
    simp only [Sym.byteOf, UInt8.toNat_ofNat', BitVec.toNat_ofNat]
    have : (if one = true then (1 : UInt8) else 0).toNat = if one = true then 1 else 0 := by cases one <;> rfl
    rw [this, ← hone]
    omega
  have hwd : s.width = 1 + 2 * s.groups.length := rfl
  have rs : ∀ {r : Reg64} {n : Nat}, (reg m0 r).toNat = n → reg m0 r = BitVec.ofNat 64 n := fun h ↦ by rw [← h, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨⟨s.width, s.groups.length, half, eqr.length, one, reg m0 .rdx, reg m0 .r8, reg m0 .rsi, sF, eF, kF 0⟩, hEn,
    ⟨hwd, ?_, rfl, rfl, rfl, rs hcx, rfl, rs hr9, by rw [← hr9]; exact (reg m0 .r9).isLt, hh4, hhE, ⟨hA.1.1, by decide, fun i hi ↦ ⟨⟨mapA i hi, hA.2.1 i hi⟩, stk hA.1 i hi, fun hq ↦ ?_⟩⟩, eH, eO,
      ⟨hnS, show 0 < 192 * s.width by omega, fun i hi ↦ ro (iSt i hi) ?_⟩, fun c hc ↦ (hsF c hc).1, heq.1, fun i hi ↦ ro (iEq i hi) (scs_some (fun i hi c hc ↦ (heF i hi).1 c hc) hi), fun i hi c hc ↦ (heF i hi).1 c hc,
      ⟨hnF, by decide, fun i hi ↦ ro (iF i hi) (sF' hsum i hi)⟩, fun c hc ↦ ?_, tb, vt (messageSmallAVtableLabel, _) (by simp [messageSmallVtables, tableVtables]), vt (messageSmallBVtableLabel, _) (by simp [messageSmallVtables, tableVtables]),
      vt (messageSmallCVtableLabel, _) (by simp [messageSmallVtables, tableVtables])⟩,
    ⟨rfl, rfl, rfl, rfl, fun c hc ↦ (hsF c hc).2, fun i hi ↦ (heF i hi).2, (hkF 0 (by simp)).2⟩⟩
  · show 192 * s.width < 2 ^ 64
    unfold NoWrap at hnS
    omega
  · have h1 : (reg m0 .rdi).toNat ≤ (argA m0 + BitVec.ofNat 64 i).toNat ∧ (argA m0 + BitVec.ofNat 64 i).toNat < (reg m0 .rdi).toNat + 48 := (NativeRustcX64.Sym.inRange_iff hQ.1.1).1 hq
    have h2 : (off (rspOf m0) 8 + BitVec.ofNat 64 i).toNat = _ := ProverX64V3Clmul.KeccakGkr.StepSums.toNat_off hA.1.1 hi
    have h3 : argA m0 + BitVec.ofNat 64 i = off (rspOf m0) 8 + BitVec.ofNat 64 i := rfl
    rw [h3, h2] at h1
    unfold Apart at hap
    omega
  · have hi : i < 192 * s.width := hi
    have := vecW_some (hsF (i / 192) (by omega)).1 (i := i % 192) (by omega)
    rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 192 * (i / 192) + i % 192 = i by omega] at this
  · have := (hkF 0 (by simp)).1 c hc
    rwa [Nat.mul_zero, Nat.zero_add] at this

end

end ProverAsm.Bus.X64.Table.Small
