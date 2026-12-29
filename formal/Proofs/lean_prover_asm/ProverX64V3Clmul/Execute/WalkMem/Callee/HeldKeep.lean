module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.SwapFacts

/-!
# A call that leaves the `Mem` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.WalkMem.Callee.Held`: `MemCallPre.foot_ok`, the bytes that the `Mem` and
`TABLE` read; `MemHeld.out_off`, a result apart from them; `MemCallPost.of_keepW` and `MemCallPost.of_keep`, a call that
writes only its result is a call on the `Mem`, which it leaves.
-/

namespace ProverX64V3Clmul.Execute.WalkMem

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)
open ProverX64V3Clmul.Hints
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' : RtState} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr} {m m' : MachineData}

/-- **A byte the `Mem`'s representation or `TABLE` reads**, at a call on the `Mem`: not the
runtime's, off the call's stack and return slot, mapped. -/
theorem MemCallPre.foot_ok (P : MemCallPre rt S σ ma hm x tb m) {p : BitVec 64}
    (hp : memFoot ma hm x p ∨ TableMem tb p) :
    ¬ σ.own p ∧ ¬ scratchRet m S p ∧ (m.dmem.get? p).isSome := by
  have H := P.held
  have hsnw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := Calib.frame_noWrap P.rt.1
  rcases hp with (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩) | hpr
  · have hnw : NoWrap r.1 r.2 := H.disj.1 r hr
    refine ⟨H.notOwned p ⟨r, hr, hpr⟩, not_in_of_apart hnw hsnw (P.stack r hr) hpr, ?_⟩
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact isSome_of_mapped' H.mapped hpr
    · exact isSome_of_mapped' (H.live r hr').2.1 hpr
  · obtain ⟨hw1, hw2⟩ := links_words H.full
    obtain ⟨hnw, hby, hno, -, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
    refine ⟨hno p ⟨_, List.mem_singleton_self _, hpr⟩,
      not_in_of_apart hnw hsnw (P.emptyStack h0) hpr, ?_⟩
    have := hby (p - hm.ctrl).toNat (by simpa [InRange] using hpr)
    rw [add_sub_toNat'] at this
    rw [this]
    rfl
  · have ht := H.table
    rcases hpr with hpr | ⟨g, rfl, b, hb, hpb⟩
    · exact ⟨ht.2.2.1 p ⟨_, List.mem_singleton_self _, hpr⟩,
        not_in_of_apart ht.2.1 hsnw P.tableOff.1 hpr, isSome_of_mapped' ht.1 hpr⟩
    · obtain ⟨hl, hbm, hbnw⟩ := ht.2.2.2.2.2.2.2.1 b hb
      refine ⟨fun ho ↦ P.rt.2.2.1.1 b hl _ hpb (by rwa [add_sub_toNat']),
        not_in_of_apart hbnw hsnw (P.tableOff.2 g rfl b hb) hpb, isSome_of_mapped' hbm hpb⟩

/-- **A result apart from the `Mem` and `TABLE`**: the `n` bytes at `out`, apart from the `Mem`'s
regions, its links' static empty group and `TABLE` and its blocks, miss the `Mem`'s footprint and
`TABLE`'s memory. -/
theorem MemHeld.out_off {d : DataMem} (H : MemHeld σ d ma hm x tb) {out : BitVec 64} {n : Nat}
    (hnw : NoWrap out n) (hreg : ∀ r ∈ memRegions ma hm x, Apart out n r.1 r.2)
    (hemp : hm.t.mask = 0 → Apart hm.ctrl 16 out n) (hoff : OffTable tb [(out, n)]) :
    ∀ p, InRange out n p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p := by
  intro p hp
  refine ⟨?_, ?_⟩
  · rintro (⟨r, hr, hpr⟩ | ⟨h0, hpr⟩)
    · exact not_in_of_apart hnw (H.disj.1 r hr) (hreg r hr) hp hpr
    · obtain ⟨hw1, hw2⟩ := links_words H.full
      obtain ⟨hnwc, -⟩ := H.empty.1 hm.ctrl hw1 (by rw [← h0]; exact hw2)
      exact not_in_of_apart hnwc hnw (hemp h0) hpr hp
  · have ht := H.table
    rcases hoff _ List.mem_cons_self with ⟨hT, hB⟩
    rintro (hpr | ⟨g, rfl, b, hb, hpb⟩)
    · exact not_in_of_apart hnw ht.2.1 hT hp hpr
    · exact not_in_of_apart hnw (ht.2.2.2.2.2.2.2.1 b hb).2.2 (hB g rfl b hb) hp hpb

/-- **A call that leaves the `Mem`**, writing only the bytes `W` besides its stack (off the
`Mem`'s footprint and `TABLE`'s memory), none the runtime's after. -/
theorem MemCallPost.of_keepW (P : MemCallPre rt S σ ma hm x tb m) {W : BitVec 64 → Prop}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop}
    (hout : ∀ p, W p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p)
    (hF : KeccakGkr.Frame rt σ σ' (scratch m S) W m m') (hsv : SavedOff σ.own m m')
    (hdf : m'.df = false) (hno : ∀ p, W p → ¬ σ'.own p) (hswap : LiveSwap σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x W eb ret m m' := by
  have H := P.held
  have hsc : ∀ p, scratch m S p → scratchRet m S p := fun p hp ↦ by
    unfold scratch scratchRet InRange at *
    omega
  have hkeep : ∀ p, memFoot ma hm x p ∨ TableMem tb p → m'.dmem.get? p = m.dmem.get? p := by
    intro p hp
    obtain ⟨ho, hs, hm'⟩ := P.foot_ok hp
    refine hF.get_eq ho (fun h ↦ hs (hsc p h)) (fun h ↦ ?_) hm'
    rcases hp with hp | hp
    · exact (hout p h).1 hp
    · exact (hout p h).2 hp
  have hown : ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone := fun p ho ↦ by
    rcases hF.2.2.2.2.1 p ho with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd ho (hno p h)
  have hlive : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb ↦ (hswap b).2 (.inl ⟨hb, by simp⟩)
  -- A new block was the runtime's or unmapped: none of the `Mem`'s bytes, mapped and not the
  -- runtime's.
  have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → ∀ p, InRange b.1 b.2 p → ¬ InRange ma memBytes p := by
    intro b hb hb0 p hp hpm
    have heb : b ∈ eb := by
      rcases (hswap b).1 hb with ⟨h, -⟩ | h
      · exact absurd h hb0
      · exact h
    obtain ⟨-, -, h3⟩ := hhand b heb
    have hpq := (h3 (p - b.1).toNat hp).1
    rw [add_sub_toNat'] at hpq
    have hok := P.foot_ok (p := p) (.inl (.inl ⟨_, List.mem_cons_self, hpm⟩))
    rcases hpq with h | h | h
    · exact hok.1 h
    · exact not_isNone_of_isSome hok.2.2 h
    · exact h
  refine ⟨hdf, σ', hm, tb, ?_, ?_, fun p ho ↦ (hown p ho).elim .inl fun h ↦ .inr (.inl h),
    H.frame hkeep (fun b hb ↦ hlive b (H.live b hb).1) (fun g hg b hb ↦ by
      have ht := H.table
      subst hg
      exact hlive b (ht.2.2.2.2.2.2.2.1 b hb).1) hnew (G := fun _ ↦ False) (fun p ho ↦ (hown p ho).elim .inl
      fun h ↦ .inr (.inl h)) (fun _ h ↦ h.elim), fun _ ↦ rfl, fun h ↦ ⟨h, rfl⟩, ?_, ?_,
    by simp [tableNew_self], hret⟩
  · exact ⟨⟨hsv.1, fun p hp ↦ hsv.2 p fun h ↦ hp (.inl h)⟩,
      (hF.mono (fun _ h ↦ h) fun _ h ↦ .inr (.inl h)).2⟩
  · intro i hi
    exact hkeep _ (.inl (.inl ⟨_, List.mem_cons_self, by
      show (ma + BitVec.ofNat 64 i - ma).toNat < memBytes
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      unfold memBytes
      rcases hi with h | h | h <;> omega⟩))
  · intro b
    rw [hswap b, tableNew_self]
    simp only [List.not_mem_nil, not_false_eq_true, and_true, List.append_nil, List.mem_append]
    constructor
    · rintro (h | h)
      · by_cases hb : b ∈ hm.blocks x
        · exact .inr (.inl hb)
        · exact .inl ⟨h, hb⟩
      · exact .inr (.inr h)
    · rintro (⟨h, -⟩ | h | h)
      · exact .inl h
      · exact .inl (H.live b h).1
      · exact .inr h
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl hb
    · obtain ⟨h1, h2, h3⟩ := hhand b hb
      exact .inr ⟨h1, h2, fun i hi ↦ ⟨(h3 i hi).1.imp_right (Or.imp_right False.elim),
        (h3 i hi).2⟩⟩

/-- **A call that leaves the `Mem`**, writing only the `n` bytes at `out` (off the `Mem`'s
footprint and `TABLE`'s memory, which the runtime does not take) besides its stack, and handing out
the blocks `eb`: `MemCallPost` with the `Mem` unchanged (`of_keepW` at `InRange out n`). -/
theorem MemCallPost.of_keep (P : MemCallPre rt S σ ma hm x tb m) {out : BitVec 64} {n : Nat}
    {eb : List Region} {ret : MemHdrs → MachineData → Prop}
    (hout : ∀ p, InRange out n p → ¬ memFoot ma hm x p ∧ ¬ TableMem tb p)
    (hF : KeccakGkr.Frame rt σ σ' (scratch m S) (InRange out n) m m') (hsv : SavedOff σ.own m m')
    (hdf : m'.df = false) (hno : NotOwned σ' [(out, n)]) (hswap : LiveSwap σ σ' [] eb)
    (hhand : ∀ b ∈ eb, Handed S σ σ' (fun _ ↦ False) m m' b.1 b.2) (hret : ret hm m') :
    MemCallPost rt S σ ma hm x tb x (InRange out n) eb ret m m' :=
  MemCallPost.of_keepW P hout hF hsv hdf (fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩)
    hswap hhand hret

end

end ProverX64V3Clmul.Execute.WalkMem
