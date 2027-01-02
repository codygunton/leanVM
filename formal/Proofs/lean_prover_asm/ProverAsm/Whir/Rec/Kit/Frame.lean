module

public import ProverAsm.Whir.Rec.Kit.Step
public import Elf.X64.Sym.Cfg.Cut2
public import ProverAsm.Runtime.Bytes
import ProverAsm.Heavy

/-!
# The frame of a stretch: a walk from a state of memory, and what stays

A stretch of a long body goes from a cut to a cut with all that it knows said of memory. So each walk starts from a template made at the present state, and not from the function's entry. Region `0` of a
template is the whole frame: it starts 8 bytes below the body's RSP, where a call writes its return address, and ends after the arguments on the stack. A code offset `o(%rsp)` is `o + 8` in it.

- `slot`: the address of a code offset. `FrSame L`: the frame's bytes that are in no range of `L` are the same; `FrSame.word` keeps a word that `L` is clear of.
- `OwnSame`: the bytes of blocks are the same.
- `walk_from`: a walk from a template that the present state matches. `known_word`: what its words ask. `leaf_word`: a word of the frame at a leaf.
- `leaf_keep`: `CallKept`, `FrSame` and `OwnSame` from a cut to a leaf of its walk.
- `frSame_rt`, `frSame_disp`, `ownSame_rt`, `ownSame_disp`: the same across a callee.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The address of `o(%rsp)` in the body, whose RSP is `F` below the entry's. -/
def slot (m0 : MachineData) (F o : Nat) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 o

/-- The `n` bytes at the code offset `o` are in no range of `L`. -/
def clear (L : List (Nat × Nat)) (o : Nat) (n : Nat := 8) : Bool := L.all fun r ↦ Nat.ble (o + n) r.1 || Nat.ble r.2 o

/-- **The bytes of the frame that are in no range of `L` are the same**, up to the code offset `N`. -/
def FrSame (m0 : MachineData) (F N : Nat) (L : List (Nat × Nat)) (d d' : DataMem) : Prop :=
  ∀ i < N, (∀ r ∈ L, i < r.1 ∨ r.2 ≤ i) → d'.get? (slot m0 F i) = d.get? (slot m0 F i)

/-- The bytes of the blocks `own` are the same. -/
def OwnSame (own : List (BitVec 64 × Nat)) (d d' : DataMem) : Prop := ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → d'.get? q = d.get? q

/-- The ranges of `lim` in region `0`, as code offsets. -/
def frOf (lim : List (Nat × Nat × Nat)) : List (Nat × Nat) := (lim.filter (·.1 == 0)).map fun p ↦ (p.2.1 - 8, p.2.2 - 8)

/-- A byte that no callee of the call writes, if it is not on the callee's stack: none that the runtime could change at the entry, none of the pool's, none of the caller's blocks. -/
def Still [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (q : BitVec 64) : Prop :=
  ¬ RtMem σ T sc.lines m0.dmem q ∧ ¬ PoolByte σ T pool wp cell sc m0 q ∧ ¬ InRegions ((ps, proverStateBytes) :: blocks) q

/-- **The `A` bytes of arguments on the stack**, above the return address: data memory off all that the call writes. -/
structure Args [Kraken.Labels] (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (A : Nat) : Prop where
  wrap : (rspOf m0).toNat + 8 + A ≤ 2 ^ 64
  map : Mapped m0.dmem (off (rspOf m0) 8) A
  still : ∀ i < A, Still σ T pool wp cell sc blocks ps m0 (off (off (rspOf m0) 8) i)
  task : ∀ i < A, off (off (rspOf m0) 8) i ≠ tb + addrOf inTaskDtpoffLabel

/-- The word `o(%rsp)` of a template. -/
abbrev fw (o : Nat) (v : Sym) : Write := ⟨0, o + 8, 8, v⟩

/-- Whether the leaf's state has the value `v` at offset `o` of region `r`. -/
def hasWord (A : Cut2) (S : SState) (r o : Nat) (v : Sym) : Bool :=
  Nat.ble (o + 8) (sizeAt A.toCut r) && (List.range 8).all fun i ↦ findWrite r (o + i) (S.mem ++ S.known) == some (v, i)

end

public section

/-! ## The frame's bytes -/

section
variable {m0 : MachineData} {F N : Nat} {L L' : List (Nat × Nat)} {d d' d'' : DataMem}

theorem FrSame.trans (h : FrSame m0 F N L d d') (h' : FrSame m0 F N L' d' d'') : FrSame m0 F N (L ++ L') d d'' := fun i hi hr ↦
  (h' i hi fun r hr' ↦ hr r (List.mem_append_right _ hr')).trans (h i hi fun r hr' ↦ hr r (List.mem_append_left _ hr'))

/-- The ranges `L` lie in those of `L'`. -/
theorem FrSame.mono (h : FrSame m0 F N L d d') (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) : FrSame m0 F N L' d d' := fun i hi hr ↦
  h i hi fun r hr' ↦ by
    have h1 := List.all_eq_true.mp hl r hr'
    simp only [Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq] at h1
    rcases h1 with h1 | ⟨r', hm, h1, h2⟩
    · omega
    · have := hr r' hm
      omega

theorem FrSame.byte (h : FrSame m0 F N L d d') {o n i : Nat} (hc : clear L o n = true) (ho : o + n ≤ N) (hi : i < n) :
    d'.get? (slot m0 F o + BitVec.ofNat 64 i) = d.get? (slot m0 F o + BitVec.ofNat 64 i) := by
  have e : slot m0 F o + BitVec.ofNat 64 i = slot m0 F (o + i) := by
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  refine h _ (by omega) fun r hr ↦ ?_
  have := List.all_eq_true.mp hc r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this
  omega

/-- **A word of the frame** that no range of `L` meets. -/
theorem FrSame.word (h : FrSame m0 F N L d d') {o v : Nat} (hc : clear L o = true) (ho : o + 8 ≤ N) (hw : WordAt d (slot m0 F o) 8 v) : WordAt d' (slot m0 F o) 8 v :=
  hw.of_agree fun _ hi ↦ h.byte hc ho hi

theorem OwnSame.trans {own : List (BitVec 64 × Nat)} (h : OwnSame own d d') (h' : OwnSame own d' d'') : OwnSame own d d'' := fun b hb q hq ↦ (h' b hb q hq).trans (h b hb q hq)

theorem OwnSame.sub {own own' : List (BitVec 64 × Nat)} (h : OwnSame own d d') (hs : ∀ b ∈ own', b ∈ own) : OwnSame own' d d' := fun b hb ↦ h b (hs b hb)

end

/-! ## Walks from a state -/

section
variable [Host] {k : Nat} {code : List Directive} {A : Cut2} {g : Nat → BitVec 64} {st : MachineState}

/-- **A walk from the template `A`** that the present state matches. -/
theorem walk_from (hp : Placed code k) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i))
    (hwf : (A.envAt k g st.data).WFRo) (hm : Match (A.envAt k g st.data) A.S st.data) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  walk_then hp hw hwf hret hpc hm cont

end

section
variable [Kraken.Labels] {A : Cut2} {g : Nat → BitVec 64} {d d1 : MachineData} {ret : BitVec 64} {S : SState}

/-- **Regions that are mapped, do not wrap and are pairwise apart** make a template's environment well formed. -/
theorem wf_of (h1 : ∀ r ∈ A.regions g, Mapped d.dmem r.1 r.2 ∧ NoWrap r.1 r.2) (h2 : (A.regions g).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : (A.env g d ret).WFRo where
  noWrap r b n hb := (h1 _ (List.mem_of_getElem? hb)).2
  mapped r b n hb := (h1 _ (List.mem_of_getElem? hb)).1
  disjointOf r r' b b' n n' _ hne hb hb' := by
    have hb : (A.regions g)[r]? = some (b, n) := hb
    have hb' : (A.regions g)[r']? = some (b', n') := hb'
    obtain ⟨l1, e1⟩ := List.getElem?_eq_some_iff.mp hb
    obtain ⟨l2, e2⟩ := List.getElem?_eq_some_iff.mp hb'
    have hp := List.pairwise_iff_getElem.mp h2
    rcases Nat.lt_trichotomy r r' with hl | hl | hl
    · have := hp r r' l1 l2 hl
      rw [e1, e2] at this
      exact this
    · exact absurd hl hne
    · have := hp r' r l2 l1 hl
      rw [e1, e2] at this
      exact this.symm

/-- What a template's word asks of memory. -/
theorem known_word {a : BitVec 64} {v : BitVec 64} (h : WordAt d.dmem a 8 v.toNat) {i : Nat} (hi : i < 8) : d.dmem.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i) := by
  rw [h.byte hi]
  unfold Sym.byteOf
  rw [Nat.pow_mul]

/-- **A word at a leaf**: the value that the leaf's state has there. -/
theorem leaf_word (hm : Match (A.env g d ret) S d1) {r o : Nat} {v : Sym} (h : hasWord A S r o v = true) {b : BitVec 64} {n : Nat} (hb : (A.regions g)[r]? = some (b, n)) :
    WordAt d1.dmem (b + BitVec.ofNat 64 o) 8 (v.eval (A.env g d ret)).toNat := by
  simp only [hasWord, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨hs, hw⟩ := h
  rw [sizeAt_of hb] at hs
  refine wordAt_of_digits (BitVec.isLt _) fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hm.withKnownMemory.mem r b n hb (o + i) (by omega)]
  unfold memByte
  rw [hw i hi]
  show some (Sym.byteOf _ i) = _
  unfold Sym.byteOf
  rw [Nat.pow_mul]

end

/-! ## What stays from a cut to a leaf -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f f' F A : Nat} {q : BitVec 64} {G Gr W : BitVec 64 → Prop} {L : List (Nat × Nat)}

local notation "Kept'" => CallKept rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks ps m0
local notation "Args'" => Args σ T pool wp tb cell sc blocks ps m0 A

theorem Home.slot_nat (H : Home') (hA : (rspOf m0).toNat + 8 + A ≤ 2 ^ 64) (hF : F ≤ S) {o : Nat} (ho : o < F + 8 + A) : (slot m0 F o).toNat = (rspOf m0).toNat - F + o := by
  have h1 := H.rsp
  unfold slot
  rw [toNat_add_ofNat _ _ (by rw [H.sub hF]; omega), H.sub hF]

/-- The stack is still. -/
theorem Home.still (H : Home') (hq : scratchRet m0 S q) : Still σ T pool wp cell sc blocks ps m0 q := ⟨(H.stk_rt hq).2, fun hp ↦ (H.poolByte hp).1 hq, H.stk_blocks hq⟩

/-- A byte of the frame, the return address or the arguments. -/
theorem slot_cases (H : Home') (hA : Args') (hF : F ≤ S) {o : Nat} (ho : o < F + 8 + A) :
    Still σ T pool wp cell sc blocks ps m0 (slot m0 F o) ∧ slot m0 F o ≠ tb + addrOf inTaskDtpoffLabel ∧ (o < F + 8 → scratchRet m0 S (slot m0 F o)) := by
  have h1 := H.rsp
  have h2 := H.slot_nat hA.wrap hF ho
  by_cases h : o < F + 8
  · have hs : scratchRet m0 S (slot m0 F o) := H.stkR.mpr (by omega)
    exact ⟨H.still hs, fun he ↦ H.taskOff.1 (he ▸ hs), fun _ ↦ hs⟩
  · have e : slot m0 F o = off (off (rspOf m0) 8) (o - F - 8) := by
      have h3 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by have := hA.wrap; omega)
      apply BitVec.eq_of_toNat_eq
      have := hA.wrap
      rw [h2, off, toNat_add_ofNat _ _ (by rw [h3]; omega), h3]
      omega
    rw [e]
    exact ⟨hA.still _ (by omega), hA.task _ (by omega), fun h' ↦ absurd h' h⟩

theorem _root_.ProverAsm.Contract.Whir.CallKept.still_rt (h : Kept' f blocks ps m0 σ' lines' own m) (hq : Still σ T pool wp cell sc blocks ps m0 q) : ¬ RtMem σ' T lines' m.dmem q := fun hx ↦
  (h.back hx).elim hq.1 fun ⟨r, hr, hin⟩ ↦ hq.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩

/-- **A still byte across a call into the runtime.** -/
theorem _root_.ProverAsm.Contract.Whir.CallKept.still_keep_rt (h : Kept' f blocks ps m0 σ' lines' own m) (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (hq : Still σ T pool wp cell sc blocks ps m0 q) (hs : ¬ scratch m Sr q)
    (hG : ¬ G q) : m'.dmem.get? q = m.dmem.get? q := hp.2.2.2.1 q fun hx ↦ by
  rcases hx with hx | hx | hx | hx
  · exact h.still_rt hq (.inl hx)
  · exact hs hx
  · exact hG hx
  · exact h.still_rt hq (.inr (.inl hx))

/-- **A still byte across a call that dispatches.** -/
theorem _root_.ProverAsm.Contract.Whir.CallKept.still_keep_disp (h : Kept' f blocks ps m0 σ' lines' own m) (hq : Still σ T pool wp cell sc blocks ps m0 q) (hs : ¬ scratch m Sr q) :
    ¬ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q := fun hx ↦ by
  rcases h.disp_back hx with hx | hx | hx
  · exact hs hx
  · exact h.still_rt hq hx
  · exact hq.2.1 (h.disp_pool hx)

/-- A slot of the body is above a callee's stack. -/
theorem slot_scratch (H : Home') (hA : Args') (h : Kept' (F + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (F + 8) ≤ S) {o : Nat} (ho : o < F + 8 + A) : ¬ scratch m Sr (slot m0 F o) := fun hx ↦ by
  have h1 := H.rsp
  have h2 := H.slot_nat hA.wrap (F := F) (by omega) ho
  have := (h.callee_stk H hSr).mp hx
  omega

/-- **The frame across a call into the runtime**, which was given only the ranges `L` of it. -/
theorem frSame_rt (H : Home') (hA : Args') (h : Kept' (F + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (F + 8) ≤ S) (hp : RtPostRel rt Sr σ' σ'' G Gr m m')
    (hG : ∀ o < F + 8 + A, G (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) : FrSame m0 F (F + 8 + A) L m.dmem m'.dmem := fun o ho hr ↦
  h.still_keep_rt hp (slot_cases H hA (by omega) ho).1 (slot_scratch H hA h hSr ho) fun hg ↦ by
    obtain ⟨r, hm, h1, h2⟩ := hG o ho hg
    have := hr r hm
    omega

/-- **The frame across a call that dispatches.** -/
theorem frSame_disp (H : Home') (hA : Args') (h : Kept' (F + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (F + 8) ≤ S)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ W q)
    (hW : ∀ o < F + 8 + A, W (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) : FrSame m0 F (F + 8 + A) L m.dmem m'.dmem := fun o ho hr ↦
  hs _ fun hx ↦ hx.elim (h.still_keep_disp (slot_cases H hA (by omega) ho).1 (slot_scratch H hA h hSr ho)) fun hg ↦ by
    obtain ⟨r, hm, h1, h2⟩ := hW o ho hg
    have := hr r hm
    omega

theorem ownSame_rt (H : Home') (h : Kept' f blocks ps m0 σ' lines' own m) (hf : 48 ≤ f) (hSr : Sr + f ≤ S) (hp : RtPostRel rt Sr σ' σ'' G Gr m m') {bs : List (BitVec 64 × Nat)}
    (hb : ∀ b ∈ bs, b ∈ own) (hG : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ G q) : OwnSame bs m.dmem m'.dmem := fun b hm q hq ↦
  h.own_keep_rt H hf hSr hp (hb b hm) hq (hG b hm q hq)

theorem ownSame_disp (H : Home') (h : Kept' f blocks ps m0 σ' lines' own m) (hSr : Sr + f ≤ S)
    (hs : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ W q) {bs : List (BitVec 64 × Nat)}
    (hb : ∀ b ∈ bs, b ∈ own) (hW : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ W q) : OwnSame bs m.dmem m'.dmem := fun b hm q hq ↦
  hs q fun hx ↦ hx.elim (h.own_keep_disp H hSr (hb b hm) hq) (hW b hm q hq)

/-- **From a cut to a leaf of its walk.** Region `0` of the environment is the frame; `lim` has the ranges that the walk writes: in region `0` below the pushed registers, and in regions that lie in held
blocks or in the `ProverState`. -/
theorem leaf_keep (H : Home') (hA : Args') (h : Kept' F blocks ps m0 σ' lines' own m) (hF : 48 ≤ F) (hS : F + 8 ≤ S) {env : Env} (he : env.mem0 = m.dmem) (hd : env.df = m.df) (hwf : env.WFRo)
    (h0 : env.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 (F + 8), F + 16 + A)) {Sy : SState} (hm : Match env Sy m') (hsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f')
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin Sy lim = true)
    (hl : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ F) ∨ (p.1 ≠ 0 ∧ ∀ b n, env.regions[p.1]? = some (b, n) → p.2.2 ≤ n ∧ ∀ q, InRange b n q → InRange ps proverStateBytes q ∨ InRegions own q)) :
    Kept' f' blocks ps m0 σ' lines' own m' ∧ FrSame m0 F (F + 8 + A) (frOf lim) m.dmem m'.dmem ∧
      ∀ q, ¬ scratchRet m0 S q → (∀ p ∈ lim, p.1 ≠ 0 → ∀ b n, env.regions[p.1]? = some (b, n) → ¬ (b.toNat + p.2.1 ≤ q.toNat ∧ q.toNat < b.toNat + p.2.2)) → m'.dmem.get? q = m.dmem.get? q := by
  have h1 := H.rsp
  have h2 : (rspOf m0 - BitVec.ofNat 64 (F + 8)).toNat = (rspOf m0).toNat - (F + 8) := H.sub hS
  have hs := hm.sameOutside_within hwf hw
  rw [he] at hs
  have hk := hm.kept_ro hwf
  rw [he] at hk
  refine ⟨h.walk H (by omega) hsp (hm.df.trans hd) hk hs fun q ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_, fun o ho hr ↦ hs _ fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_, fun q hq hr ↦ hs q fun ⟨p, hp, b, n, hb, h3, h4⟩ ↦ ?_⟩
  · rcases hl p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine .inl ⟨H.stk.mpr (by omega), fun hx ↦ ?_⟩
      have := (H.pushes (by omega)).mp hx
      omega
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hn := hwf.noWrap _ b n hb
      exact .inr (h7 q ((inRange_iff hn).mpr (by omega)))
  · have hn := H.slot_nat hA.wrap (F := F) (by omega) ho
    rcases hl p hp with ⟨hp0, h5⟩ | ⟨hp0, h5⟩
    · rw [hp0, h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      have := hr (p.2.1 - 8, p.2.2 - 8) (List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨hp, by simp [hp0]⟩, rfl⟩)
      simp only at this
      omega
    · obtain ⟨h6, h7⟩ := h5 b n hb
      have hw' := hwf.noWrap _ b n hb
      have hst := (slot_cases H hA (F := F) (by omega) ho).1
      rcases h7 (slot m0 F o) ((inRange_iff hw').mpr (by omega)) with hx | ⟨b', hb', hx⟩
      · exact hst.2.2 ⟨_, List.mem_cons_self, hx⟩
      · exact (h.own_src hb' hx).elim hst.1 fun ⟨r, hr', hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr', hin⟩
  · by_cases hp0 : p.1 = 0
    · rcases hl p hp with ⟨-, h5⟩ | ⟨h5, -⟩
      · rw [hp0, h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        exact hq (H.stkR.mpr (by omega))
      · exact h5 hp0
    · exact hr p hp hp0 b n hb ⟨h3, h4⟩

end

end

end ProverAsm.Whir.Rec.Kit
