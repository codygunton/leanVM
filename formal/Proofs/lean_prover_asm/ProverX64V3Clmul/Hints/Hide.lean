module

public import ProverX64V3Clmul.Hints.RunKit
public import ProverAsm.Runtime.DispatchRt

/-!
# A run whose frozen blocks are hidden from its live ones (x86-64)

`TABLE`'s closure, and all that it calls, write and free blocks that they know only as live ones. So their proofs take a run that may
write every live block (`OkW`). A claim's run has live blocks that it may only read (`Frozen`): those of a value that several claims
share.

`RunCfg.hide F d0` is the same run, the same memory and the same steps, with the blocks `F` taken off the live ones. Its runtime has
the bytes of `F` as its own, with the values that `d0` gives them (`hideRt`): so the run does not touch them, and at its end they
still have those values. Its state `σ` stands for the state `σ.up F`, where `F` is live.

`RunCfg.hide_ok`: it is a run that may write every live block, if each frozen byte is in `F`.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym
open NativeRustcX64.Sym.Cfg (SpecR)

@[expose] public section

/-- The state that `σ` stands for: the blocks `F` live, not the runtime's. -/
def RtState.up (F : List (BitVec 64 × Nat)) (σ : RtState) : RtState :=
  { σ with own := fun q ↦ σ.own q ∧ ¬ InWords F q, live := F ++ σ.live }

/-- The state `σ` with the blocks `F` the runtime's, `L` its live blocks. -/
def RtState.down (F L : List (BitVec 64 × Nat)) (σ : RtState) : RtState :=
  { σ with own := fun q ↦ σ.own q ∨ InWords F q, live := L }

/-- **The runtime `rt` with the blocks `F` hidden**, their bytes as in `d0`. -/
def hideRt (rt : Runtime) (F : List (BitVec 64 × Nat)) (d0 : DataMem) : Runtime where
  budget := rt.budget
  current := rt.current
  pre σ := rt.pre (σ.up F)
  Inv σ d := rt.Inv (σ.up F) d ∧ ∀ q, InWords F q → σ.own q ∧ d.get? q = d0.get? q
  inv_frame _ d d' h hd := ⟨rt.inv_frame _ d d' h.1 fun q hq ↦ hd q hq.1, fun q hq ↦ ⟨(h.2 q hq).1, (hd q (h.2 q hq).1).trans (h.2 q hq).2⟩⟩
  inv_rec σ d h i hi ht := by
    obtain ⟨h1, v, h2, h3, h4⟩ := rt.inv_rec (σ.up F) d h.1 i hi ht
    exact ⟨fun q hq ↦ (h1 q hq).1, v, h2, h3, fun hv ↦ ⟨fun q hq ↦ ((h4 hv).1 q hq).1, (h4 hv).2⟩⟩
  inv_tls σ σ' d h h' i ht ht' := rt.inv_tls (σ.up F) (σ'.up F) d h.1 h'.1 i ht ht'

/-- **The run `C` with the blocks `F` hidden** (see the module's docstring). -/
def RunCfg.hide (C : RunCfg) (F : List (BitVec 64 × Nat)) (d0 : DataMem) : RunCfg :=
  { C with rt := hideRt C.rt F d0, Frozen := fun _ _ ↦ False }

/-- **What hiding `F` takes**: the runtime's invariant sees of a state its bytes, its blocks in any order, and its threads; and the
blocks `F` are good live blocks in `d0`, off the GOT slots. -/
structure HideOk [Kraken.Labels] (rt : Runtime) (F : List (BitVec 64 × Nat)) (d0 : DataMem) : Prop where
  ext : ∀ σ σ' d, rt.Inv σ d → (∀ q, σ'.own q ↔ σ.own q) → σ'.live.Perm σ.live → σ'.tls = σ.tls → σ'.thr = σ.thr → σ'.arg = σ.arg → rt.Inv σ' d
  live : ∀ b ∈ F, Mapped d0 b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64
  apart : F.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2
  got : ∀ b ∈ F, GotApart b.1 b.2

end

public section

private theorem apart_comm {b b' : BitVec 64 × Nat} (h : Apart b.1 b.2 b'.1 b'.2) : Apart b'.1 b'.2 b.1 b.2 := by
  unfold Apart at *; omega

private theorem at_off (a q : BitVec 64) : a + BitVec.ofNat 64 (q - a).toNat = q := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

private theorem in_at {a : BitVec 64} {n i : Nat} (hi : i < n) : InRange a n (a + BitVec.ofNat 64 i) := by
  unfold InRange
  have h : (a + BitVec.ofNat 64 i - a).toNat ≤ i := by
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by rw [BitVec.add_comm, BitVec.add_sub_cancel], BitVec.toNat_ofNat]
    exact Nat.mod_le _ _
  omega

variable [Kraken.Labels] {rt : Runtime} {F : List (BitVec 64 × Nat)} {d0 : DataMem} {S : Nat}

omit [Kraken.Labels] in
/-- The live blocks in another order. -/
theorem LiveApart.perm {σ : RtState} {d : DataMem} {L : List (BitVec 64 × Nat)} (h : LiveApart σ d) (hp : L.Perm σ.live) :
    LiveApart { σ with live := L } d :=
  ⟨fun b hb ↦ h.1 b (hp.subset hb), (hp.pairwise_iff fun h ↦ apart_comm h).mpr h.2.1, fun b hb ↦ h.2.2 b (hp.subset hb)⟩

/-- The hidden blocks are off the live ones. -/
theorem HideOk.off (_ : HideOk rt F d0) {σ : RtState} {d : DataMem} (hi : (hideRt rt F d0).Inv σ d) (hl : LiveApart σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬ InWords F q := fun hF ↦
  hl.1 b hb _ hq (by rw [at_off]; exact (hi.2 q hF).1)

/-- **The live blocks of the state that `σ` stands for** are good ones. -/
theorem HideOk.up_live (H : HideOk rt F d0) {σ : RtState} {d : DataMem} (hi : (hideRt rt F d0).Inv σ d) (hl : LiveApart σ d) : LiveApart (σ.up F) d := by
  refine ⟨fun b hb i hi' ho ↦ ?_, List.pairwise_append.mpr ⟨H.apart, hl.2.1, fun b hb b' hb' ↦ ?_⟩, fun b hb ↦ ?_⟩
  · rcases List.mem_append.mp hb with hb | hb
    · exact ho.2 ⟨b, hb, in_at hi'⟩
    · exact hl.1 b hb i hi' ho.1
  · -- A byte of both would be the runtime's and in a live block.
    obtain ⟨-, h1, -, h63, h0, h64⟩ := H.live b hb
    obtain ⟨-, h1', -, h63', h0', h64'⟩ := hl.2.2 b' hb'
    refine Classical.byContradiction fun hn ↦ ?_
    unfold Apart at hn
    unfold NoWrap at h1 h1'
    by_cases hle : b.1.toNat ≤ b'.1.toNat
    · exact H.off hi hl hb' (q := b'.1) (by unfold InRange; simpa using h0') ⟨b, hb, by unfold InRange; bv_omega⟩
    · exact H.off hi hl hb' (q := b.1) (by unfold InRange; bv_omega) ⟨b, hb, by unfold InRange; simpa using h0⟩
  · rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2⟩ := H.live b hb
      exact ⟨fun i hi' ↦ by rw [(hi.2 _ ⟨b, hb, in_at hi'⟩).2]; exact h1 i hi', h2⟩
    · exact hl.2.2 b hb

/-- **A call from the state that `σ` stands for** has its precondition. -/
theorem HideOk.up_pre (H : HideOk rt F d0) {σ : RtState} {m : MachineData} (h : RtPre (hideRt rt F d0) S σ m) : RtPre rt S (σ.up F) m := by
  obtain ⟨h1, h2, h3, h4, hg, h6⟩ := h
  exact ⟨h1, h2.1, H.up_live h2 h3, fun p hp ho ↦ h4 p hp ho.1, ⟨fun l hl ↦ ⟨(hg.1 l hl).1, (hg.1 l hl).2.1, fun i hi ho ↦ (hg.1 l hl).2.2 i hi ho.1⟩,
    fun b hb ↦ (List.mem_append.mp hb).elim (H.got b) (hg.2.1 b), hg.2.2⟩, h6⟩

/-- **A call's effect** from the state that `σ` stands for, in the run with `F` hidden: `L` the live blocks after it, but for `F`. -/
theorem HideOk.post (H : HideOk rt F d0) {σ σ' : RtState} {m m' : MachineData} {G Rel : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)}
    (hpre : RtPre (hideRt rt F d0) S σ m) (h : RtPostRel rt S (σ.up F) σ' G Rel m m') (hL : σ'.live = F ++ L ∨ (F ++ L).Perm σ'.live)
    (hG : ∀ q, G q → ¬ InWords F q) : RtPostRel (hideRt rt F d0) S σ (σ'.down F L) G Rel m m' ∧ ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → ¬ InWords F q := by
  have hp : (F ++ L).Perm σ'.live := hL.elim (fun h ↦ h ▸ List.Perm.refl _) id
  obtain ⟨⟨hr, hk⟩, hinv, hla, hs, ho, hg, ht⟩ := h
  have hla' := hla.perm hp
  have hpw := List.pairwise_append.mp hla'.2.1
  have hown : ∀ q, InWords F q → ¬ σ'.own q := fun q ⟨b, hb, hq⟩ h ↦ hla.1 b (hp.subset (List.mem_append_left _ hb)) _ hq (by rwa [at_off])
  have hoff : ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → ¬ InWords F q := fun b hb q hq ⟨b', hb', hq'⟩ ↦
    not_both_of_apart (hpw.2.2 b' hb' b hb) (H.live b' hb').2.1 (hla'.2.2 b (List.mem_append_right _ hb)).2.1 hq' hq
  have hF : ∀ q, InWords F q → m'.dmem.get? q = d0.get? q := fun q hq ↦ by
    obtain ⟨h1, h2⟩ := hpre.2.1.2 q hq
    refine (hs q fun h ↦ ?_).trans h2
    rcases h with h | h | h | h
    · exact h.2 hq
    · exact hpre.2.2.2.1 q (Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)) h1
    · exact hG q h hq
    · obtain ⟨b, hb, hq⟩ := hq
      have := (H.live b hb).1 _ hq
      rw [at_off, ← h2] at this
      exact not_none_of_some this h
  refine ⟨⟨⟨hr, fun q hq ↦ hk q fun h ↦ hq (h.imp_left And.left)⟩, ⟨?_, fun q hq ↦ ⟨.inr hq, hF q hq⟩⟩, ⟨fun b hb i hi h ↦ ?_, hpw.2.1, fun b hb ↦
    hla'.2.2 b (List.mem_append_right _ hb)⟩, fun q hq ↦ hs q fun h ↦ hq (h.imp_left And.left), fun q hq ↦ ?_, ⟨fun l hl ↦ ⟨(hg.1 l hl).1, (hg.1 l hl).2.1, fun i hi h ↦ ?_⟩,
    fun b hb ↦ hg.2.1 b (hp.subset (List.mem_append_right _ hb)), hg.2.2⟩, ht⟩, hoff⟩
  · refine H.ext σ' _ _ hinv (fun q ↦ ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h, fun h' ↦ hown q h' h⟩⟩) hp rfl rfl rfl
  · exact h.elim (hla'.1 b (List.mem_append_right _ hb) i hi) (hoff b hb _ (in_at hi))
  · rcases hq with hq | hq
    · exact (ho q hq).imp_left And.left
    · exact .inl (hpre.2.1.2 q hq).1
  · rcases h with h | ⟨b, hb, h⟩
    · exact (hg.1 l hl).2.2 i hi h
    · exact H.got b hb l hl i hi h

/-- **The state with its live blocks `F` hidden** has the precondition, `F` as in the state's memory. -/
theorem HideOk.down_pre {σ : RtState} {L : List (BitVec 64 × Nat)} {m : MachineData} (H : HideOk rt F m.dmem) (hp : σ.live.Perm (F ++ L))
    (hsF : ∀ q, scratchRet m S q → ¬ InWords F q) (h : RtPre rt S σ m) : RtPre (hideRt rt F m.dmem) S (σ.down F L) m := by
  obtain ⟨h1, hi, hl, h4, hg, h6⟩ := h
  have hl' := hl.perm hp.symm
  have hpw := List.pairwise_append.mp hl'.2.1
  have hown : ∀ q, InWords F q → ¬ σ.own q := fun q ⟨b, hb, hq⟩ ho ↦ hl'.1 b (List.mem_append_left _ hb) _ hq (by rwa [at_off])
  have hoff : ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → ¬ InWords F q := fun b hb q hq ⟨b', hb', hq'⟩ ↦
    not_both_of_apart (hpw.2.2 b' hb' b hb) (H.live b' hb').2.1 (hl'.2.2 b (List.mem_append_right _ hb)).2.1 hq' hq
  refine ⟨h1, ⟨H.ext σ _ _ hi (fun q ↦ ⟨fun h ↦ h.1.resolve_right h.2, fun h ↦ ⟨.inl h, fun h' ↦ hown q h' h⟩⟩) hp.symm rfl rfl rfl, fun q hq ↦ ⟨.inr hq, rfl⟩⟩,
    ⟨fun b hb i hi' h ↦ h.elim (hl'.1 b (List.mem_append_right _ hb) i hi') (hoff b hb _ (in_at hi')), hpw.2.1, fun b hb ↦ hl'.2.2 b (List.mem_append_right _ hb)⟩,
    fun q hq h ↦ h.elim (h4 q hq) (hsF q hq), ⟨fun l hls ↦ ⟨(hg.1 l hls).1, (hg.1 l hls).2.1, fun i hi' h ↦ ?_⟩,
      fun b hb ↦ hg.2.1 b (hp.symm.subset (List.mem_append_right _ hb)), hg.2.2⟩, h6⟩
  rcases h with h | ⟨b, hb, h⟩
  · exact (hg.1 l hls).2.2 i hi' h
  · exact H.got b hb l hls i hi' h

/-- **A call's effect in the run with `F` hidden** is one from the state that `σ` stands for. -/
theorem HideOk.unpost (H : HideOk rt F d0) {σ σ' : RtState} {m m' : MachineData} {G : BitVec 64 → Prop} (hd : ∀ q, InWords F q → m.dmem.get? q = d0.get? q)
    (h : RtPost (hideRt rt F d0) S σ σ' G m m') : RtPost rt S (σ.up F) (σ'.up F) G m m' := by
  obtain ⟨⟨hr, hk⟩, hi, hl, hs, ho, hg, ht⟩ := h
  have hF : ∀ q, InWords F q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ (hi.2 q hq).2.trans (hd q hq).symm
  refine ⟨⟨hr, fun q hq hm ↦ ?_⟩, hi.1, H.up_live hi hl, fun q hq ↦ ?_, fun q hq ↦ (ho q hq.1).imp_left fun h ↦ ⟨h, hq.2⟩,
    ⟨fun l hls ↦ ⟨(hg.1 l hls).1, (hg.1 l hls).2.1, fun i hi' h ↦ (hg.1 l hls).2.2 i hi' h.1⟩, fun b hb ↦ (List.mem_append.mp hb).elim (H.got b) (hg.2.1 b), hg.2.2⟩, ht⟩
  · by_cases hF' : InWords F q
    · rw [hF q hF']; exact hm
    · exact hk q (fun h ↦ hq (h.imp_left fun h ↦ ⟨h, hF'⟩)) hm
  · by_cases hF' : InWords F q
    · exact hF q hF'
    · exact hs q fun h ↦ hq (h.imp_left fun h ↦ ⟨h, hF'⟩)

omit [Kraken.Labels] in
/-- A block handed out is off the hidden ones. -/
theorem HideOk.handed {σ σ' : RtState} {m m' : MachineData} {G : BitVec 64 → Prop} {L : List (BitVec 64 × Nat)} {p : BitVec 64} {n : Nat}
    (h : Handed S (σ.up F) σ' G m m' p n) (hoff : ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → ¬ InWords F q) (hb : (p, n) ∈ L) :
    Handed S σ (σ'.down F L) G m m' p n :=
  ⟨h.1, h.2.1, fun i hi ↦ ⟨(h.2.2 i hi).1.imp_left And.left, fun h' ↦ h'.elim (h.2.2 i hi).2.1 (hoff _ hb _ (in_at hi)), (h.2.2 i hi).2.2⟩⟩

theorem HideOk.allocated (H : HideOk rt F d0) {σ σ' : RtState} {m m' : MachineData} {p : BitVec 64} {n : Nat} {al : BitVec 64 → Prop}
    (hpre : RtPre (hideRt rt F d0) S σ m) (h : Allocated rt S (σ.up F) σ' m m' p n al Host.refuses) : ∃ σ'', Allocated (hideRt rt F d0) S σ σ'' m m' p n al Host.refuses := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h2 with ⟨h0, hl⟩ | ⟨h0, hh, hal, hl⟩
  · exact ⟨σ'.down F σ.live, (H.post hpre h1 (.inl hl) fun _ h ↦ h.elim).1, .inl ⟨h0, rfl⟩, h3⟩
  · obtain ⟨a, b⟩ := H.post hpre h1 (L := (p, n) :: σ.live) (.inr (by rw [hl]; exact List.perm_middle)) fun _ h ↦ h.elim
    exact ⟨σ'.down F ((p, n) :: σ.live), a, .inr ⟨h0, HideOk.handed hh b List.mem_cons_self, hal, rfl⟩, h3⟩

/-- A live block is none of the hidden ones. -/
theorem HideOk.notMem (H : HideOk rt F d0) {σ : RtState} {d : DataMem} (hi : (hideRt rt F d0).Inv σ d) (hl : LiveApart σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) : b ∉ F := fun hF ↦
  H.off hi hl hb (q := b.1) (by unfold InRange; simpa using (H.live b hF).2.2.2.2.1) ⟨b, hF, by unfold InRange; simpa using (H.live b hF).2.2.2.2.1⟩

end

public section

/-- **The run with its frozen blocks hidden may write every live block** (see the module's docstring). -/
theorem RunCfg.hide_ok [Host] {C : RunCfg} (hC : C.Ok) {F : List (BitVec 64 × Nat)} {d0 : DataMem} (H : HideOk C.rt F d0)
    (hfr : ∀ d q, C.Frozen d q → InWords F q) : (C.hide F d0).OkW where
  stop := hC.stop
  run := hC.run
  own := hC.own
  ownW := hC.ownW
  stk := hC.stk
  live σ d hi hl q hq := by
    obtain ⟨b, hb, hq⟩ := hq
    have hoff := H.off hi hl hb hq
    exact (hC.live (σ.up F) d hi.1 (H.up_live hi hl) q ⟨b, List.mem_append_right _ hb, hq⟩).imp_right fun h _ ↦ h fun h' ↦ hoff (hfr d q h')
  got := hC.got
  malloc S hS σ m h := (hC.malloc S hS (σ.up F) m ⟨⟨H.up_pre h.1.1, h.1.2⟩, h.2⟩).monoR fun _ ⟨h1, h2, ⟨_, h3⟩, h4⟩ ↦
    ⟨h1, h2, H.allocated h.1.1 h3, h4⟩
  calloc S hS σ m h := (hC.calloc S hS (σ.up F) m ⟨⟨H.up_pre h.1.1, h.1.2⟩, h.2⟩).monoR fun _ ⟨h1, h2, ⟨_, h3, h4⟩, h5⟩ ↦
    let ⟨σ'', h⟩ := H.allocated h.1.1 h3
    ⟨h1, h2, ⟨σ'', h, h4⟩, h5⟩
  realloc S hS σ n0 m h := by
    have hoff : ∀ q, InRange (reg m .rdi) n0 q → ¬ InWords F q := fun q hq ↦ H.off h.1.1.2.1 h.1.1.2.2.1 h.1.2.1 hq
    refine (hC.realloc S hS (σ.up F) n0 m ⟨⟨H.up_pre h.1.1, List.mem_append_right _ h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2.1,
      fun q hq h' ↦ hoff q hq (hfr _ q h')⟩, h.2⟩).monoR fun st ⟨h1, h2, ⟨σ', h3, h4⟩, h5⟩ ↦ ⟨h1, h2, ?_, h5⟩
    rcases h3 with ⟨h0, hp, hl⟩ | ⟨h0, hp, hh, hal, hby, hl⟩
    · exact ⟨σ'.down F σ.live, .inl ⟨h0, (H.post h.1.1 hp (.inl hl) fun _ h ↦ h.elim).1, rfl⟩, h4⟩
    · have e : (F ++ σ.live).erase (reg m .rdi, n0) = F ++ σ.live.erase (reg m .rdi, n0) :=
        List.erase_append_right _ (H.notMem h.1.1.2.1 h.1.1.2.2.1 h.1.2.1)
      obtain ⟨a, b⟩ := H.post h.1.1 hp (L := (reg st.data .rax, (reg m .rsi).toNat) :: σ.live.erase (reg m .rdi, n0))
        (.inr (by rw [hl, show (σ.up F).live = F ++ σ.live from rfl, e]; exact List.perm_middle)) hoff
      exact ⟨_, .inr ⟨h0, a, HideOk.handed hh b List.mem_cons_self, hal, hby, rfl⟩, h4⟩
  free S hS σ n m h := by
    have hoff : ∀ q, InRange (reg m .rdi) n q → ¬ InWords F q := fun q hq ↦ H.off h.1.1.2.1 h.1.1.2.2.1 h.1.2.1 hq
    refine (hC.free S hS (σ.up F) n m ⟨⟨H.up_pre h.1.1, List.mem_append_right _ h.1.2.1, h.1.2.2.1, h.1.2.2.2.1,
      fun q hq h' ↦ hoff q hq (hfr _ q h')⟩, h.2⟩).monoR fun st ⟨h1, h2, ⟨σ', h3, h4⟩, h5⟩ ↦ ⟨h1, h2, ?_, h5⟩
    rcases h3 with ⟨h0, hp, hl⟩ | ⟨h0, hp, hl⟩
    · exact ⟨σ'.down F σ.live, .inl ⟨h0, (H.post h.1.1 hp (.inl hl) fun _ h ↦ h.elim).1, rfl⟩, h4⟩
    · have e : (F ++ σ.live).erase (reg m .rdi, n) = F ++ σ.live.erase (reg m .rdi, n) :=
        List.erase_append_right _ (H.notMem h.1.1.2.1 h.1.1.2.2.1 h.1.2.1)
      exact ⟨σ'.down F (σ.live.erase (reg m .rdi, n)), .inr ⟨h0, (H.post h.1.1 hp (.inl (by rw [hl]; exact e)) hoff).1, rfl⟩, h4⟩
  memcpy S hS m h := hC.memcpy S hS m ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.weaken fix⟩, h.1.2⟩, h.2⟩
  memmove S hS m h := hC.memmove S hS m ⟨⟨⟨h.1.1.1, h.1.1.2.weaken fix⟩, h.1.2⟩, h.2⟩
  memset S hS m h := hC.memset S hS m ⟨⟨⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.weaken fix⟩, h.1.2⟩, h.2⟩
  thaw _ _ h := h
where
  fix : ∀ p b, C.rt.Fixes p b → (hideRt C.rt F d0).Fixes p b := fun _ _ h σ d hi ↦ ⟨(h _ d hi.1).1.1, (h _ d hi.1).2⟩

end

#guard_axioms RunCfg.hide_ok

end ProverAsm.Runtime
