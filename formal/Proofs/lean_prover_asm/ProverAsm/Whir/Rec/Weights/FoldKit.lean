module

public import ProverAsm.Whir.Rec.Commit.Walk0
public import ProverAsm.Whir.Rec.Kit.WideWalk
import ProverAsm.Heavy

/-!
# The folded rows: steps in held blocks

- `part`: bytes `o` to `o + n` of a held block, as a region of a walk. `extra_one`, `extra_two`: one such region, two of two blocks.
- `seg_walk`: a walk over the frame and the regions `es`. `seg_leaf`: what stays at its leaf, where the walk may also write held blocks that are not followed.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A state on the way that also keeps the `ProverState`**: no step of the stretch writes it. -/
structure Way [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData)
    (d1 : DataMem) (own1 : List (BitVec 64 × Nat)) (f : Nat) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (m : MachineData) : Prop
    extends Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m where
  state : OwnSame [(ps, proverStateBytes)] d1 m.dmem

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m : MachineData} {d1 : DataMem} {own own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k f : Nat} {st s0 st' : MachineState} {A : Cut2} {g : Nat → BitVec 64}
  {es : List (BitVec 64 × Nat)} {L L' : List (Nat × Nat)}

/-- **A part of a held block**: data memory off the stack. -/
theorem part (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {c : BitVec 64 × Nat} (hc : c ∈ own) {o n : Nat} (ho : o + n ≤ c.2) :
    Mapped m.dmem (off c.1 o) n ∧ NoWrap (off c.1 o) n ∧ (∀ q, InRange (off c.1 o) n q → InRange c.1 c.2 q) ∧ (∀ q, InRange (off c.1 o) n q → ¬ scratchRet m0 S q) := by
  have hl := hk.la.2.2 _ (hk.own.live _ hc)
  have hw : c.1.toNat + c.2 ≤ 2 ^ 64 := hl.2.1
  by_cases h0 : n = 0
  · subst h0
    refine ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), ?_, fun q hq ↦ absurd hq (Nat.not_lt_zero _), fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
    have := (off c.1 o).isLt
    unfold NoWrap
    omega
  have e : (off c.1 o).toNat = c.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  have hn : NoWrap (off c.1 o) n := by unfold NoWrap; rw [e]; omega
  have hin : ∀ q, InRange (off c.1 o) n q → InRange c.1 c.2 q := fun q hq ↦ by
    rw [inRange_iff hn, e] at hq
    exact (inRange_iff hl.2.1).mpr (by omega)
  refine ⟨fun i hi ↦ ?_, hn, hin, fun q hq ↦ hk.own_stk H hc (hin q hq)⟩
  have := hl.1 (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

theorem extra_one (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {c : BitVec 64 × Nat} (hc : c ∈ own) {o n : Nat} (hn : 0 < n)
    (ho : o + n ≤ c.2) : Extra S m0 m [(off c.1 o, n)] := by
  obtain ⟨h1, h2, -, h4⟩ := part H hk hc ho
  exact ⟨fun r hr ↦ List.mem_singleton.mp hr ▸ ⟨h1, h2, hn⟩, fun r hr ↦ List.mem_singleton.mp hr ▸ h4, List.pairwise_singleton _ _⟩

/-- One more region, apart from the others. -/
theorem _root_.ProverAsm.Whir.Rec.Kit.Extra.cons {r : BitVec 64 × Nat} (h1 : Extra S m0 m [r]) (h2 : Extra S m0 m es) (ha : ∀ r' ∈ es, Apart r.1 r.2 r'.1 r'.2) : Extra S m0 m (r :: es) :=
  ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ h1.map x (e ▸ List.mem_singleton_self _)) (h2.map x), fun x hx ↦ (List.mem_cons.mp hx).elim (fun e ↦ h1.stk x (e ▸ List.mem_singleton_self _)) (h2.stk x),
    List.pairwise_cons.mpr ⟨ha, h2.apart⟩⟩

/-- Parts of two held blocks are apart. -/
theorem parts_apart (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {c c' : BitVec 64 × Nat} (hc : c ∈ own) (hc' : c' ∈ own) (hne : c ≠ c')
    {o n o' n' : Nat} (hn : 0 < n) (hn' : 0 < n') (ho : o + n ≤ c.2) (ho' : o' + n' ≤ c'.2) : Apart (off c.1 o) n (off c'.1 o') n' := by
  obtain ⟨-, h2, h3, -⟩ := part H hk hc ho
  obtain ⟨-, h2', h3', -⟩ := part H hk hc' ho'
  exact Fragment.apart_of_disjoint hn hn' h2 h2' fun q hq hq' ↦ hne (live_eq hk.la (hk.own.live _ hc) (hk.own.live _ hc') (h3 q hq) (h3' q hq'))

/-- Two parts of one held block. -/
theorem part_apart (hk : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {c : BitVec 64 × Nat} (hc : c ∈ own)
    {o n o' n' : Nat} (ho : o + n ≤ o') (ho' : o' + n' ≤ c.2) : Apart (off c.1 o) n (off c.1 o') n' := by
  have hw : c.1.toNat + c.2 ≤ 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ hc)).2.1
  by_cases h : c.1.toNat + o' = 2 ^ 64
  · have h0 : (off c.1 o').toNat = 0 := by
      unfold off
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have := c.1.isLt
      omega
    by_cases h1 : c.1.toNat + o = 2 ^ 64
    · have h2 : (off c.1 o).toNat = 0 := by
        unfold off
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        have := c.1.isLt
        omega
      unfold Apart
      omega
    · have e : (off c.1 o).toNat = c.1.toNat + o := toNat_add_ofNat _ _ (by omega)
      unfold Apart
      omega
  · have e : (off c.1 o).toNat = c.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have e' : (off c.1 o').toNat = c.1.toNat + o' := toNat_add_ofNat _ _ (by omega)
    unfold Apart
    omega

/-- **A walk over the frame and the regions `es`.** -/
theorem seg_walk (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) {jt : List (Nat × Nat)} {cuts : List Nat} {lv : List Leaf} (hw : run recCode jt cuts A.i A.S = some lv)
    (hA : WideAt m0 recFrame es A g) (hE : Extra S m0 st.data es) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : ∀ p ∈ A.regs, p = (.rsp, .ptr 0 8) ∨ (∃ o : Nat, p.2 = .ptr 0 ((o + 8 : Nat) : Int) ∧ reg st.data p.1 = fr m0 o) ∨ reg st.data p.1 = p.2.eval (A.envAt k g st.data))
    (hwords : ∀ w ∈ A.words, w.n = 8 ∧ ((w.r = 0 ∧ 8 ≤ w.off ∧ FrWord m0 (w.off - 8) (w.v.eval (A.envAt k g st.data)).toNat st.data) ∨
      ∃ i r, w.r = i + 1 ∧ es[i]? = some r ∧ WordAt st.data.dmem (r.1 + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat))
    (hlab : ∀ p ∈ A.labels, ∃ i r, p.2 = i + 1 ∧ es[i]? = some r ∧ r.1 = (Kraken.Labels.label! p.1).toBitVec)
    (hal : ∀ p ∈ A.aliases, ∃ i r, p.2.1 = i + 1 ∧ es[i]? = some r ∧ p.1.eval (A.envAt k g st.data) = r.1 + BitVec.ofInt 64 p.2.2)
    (hv : ∀ p ∈ A.vregs, VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) (hb : ∀ p ∈ A.bounds, (p.1.eval (A.envAt k g st.data)).toNat < p.2)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  refine wide_walk H hk hS hp hw hA hE hpc (fun p hp' ↦ ?_) (fun w hw ↦ ?_) (fun p hp' ↦ ?_) (fun p hp' ↦ ?_) hv hb hret hr cont
  · rcases hregs p hp' with rfl | ⟨o, h1, h2⟩ | h
    · refine hk.rsp.trans ((wide_ptr hA 0).trans ?_).symm
      simp [slot]
    · rw [h1]
      exact h2.trans (wide_ptr hA o).symm
    · exact h
  · obtain ⟨h0, h | h⟩ := hwords w hw
    · obtain ⟨h1, h2, h3⟩ := h
      refine ⟨h0, ?_⟩
      have e : (A.envAt k g st.data).base 0 + BitVec.ofNat 64 w.off = fr m0 (w.off - 8) := by
        have := base_slot (m0 := m0) recFrame (w.off - 8)
        rw [Nat.sub_add_cancel h2] at this
        rw [wide_base hA]
        exact this
      rw [h1, e]
      exact h3
    · obtain ⟨i, r, h1, h2, h3⟩ := h
      exact ⟨h0, by rw [h1, wide_base' hA h2]; exact h3⟩
  · obtain ⟨i, r, h1, h2, h3⟩ := hlab p hp'
    rw [h1, wide_base' hA h2, h3]
  · obtain ⟨i, r, h1, h2, h3⟩ := hal p hp'
    rw [h1, wide_base' hA h2]
    exact h3

/-- **A leaf of such a walk.** `own1`: the blocks that are followed. A region of `es` that the walk writes lies in a held block that is not one of them. -/
theorem seg_leaf (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own st.data) (hA : WideAt m0 recFrame es A g) (hE : Extra S m0 st.data es) (hsub : ∀ b ∈ own1, b ∈ own) {lf : Leaf}
    (hl : lf.Holds (A.envAt k g st.data) k st') {f' o : Nat} (hsp : lf.S.reg .rsp = some (.ptr 0 (o : Int))) (ho : o + f' = recFrame + 8) {lim : List (Nat × Nat × Nat)} (hw : writesWithin lf.S lim = true)
    (hlim : ∀ p ∈ lim, (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨ ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ own, c ∉ own1 ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q) :
    Way rt S σ T pool wp tb cell sc blocks ps m0 st.data.dmem own1 f' σ' lines' own (frOf lim) st'.data ∧
      (∀ {o : Nat} {v : Sym}, hasWord A lf.S 0 (o + 8) v = true → FrWord m0 o (v.eval (A.envAt k g st.data)).toNat st'.data) ∧
      (∀ r {v : Sym}, lf.S.reg r = some v → reg st'.data r = v.eval (A.envAt k g st.data)) ∧ ∀ r {o : Nat}, lf.S.reg r = some (.ptr 0 ((o + 8 : Nat) : Int)) → reg st'.data r = fr m0 o := by
  obtain ⟨h1, h2, h3⟩ := wide_leaf H hAr hk (by decide) hS hA hE hl hsp ho hw fun p hp ↦ (hlim p hp).imp_right fun ⟨i, r, a1, a2, a3, c, hc, _, a4⟩ ↦
    ⟨i, r, a1, a2, a3, fun q hq ↦ .inr ⟨c, hc, a4 q hq⟩⟩
  refine ⟨⟨⟨h1, h2, fun b hb q hq ↦ h3 q (hk.own_stk H (hsub b hb) hq) fun p hp i r a1 a2 hx ↦ ?_, hsub⟩, fun b hb q hq ↦ ?_⟩, fun h ↦ wide_fr hA hl h, fun r v h ↦ hl.1.regs r v h, fun r o h ↦ (hl.1.regs r _ h).trans (wide_ptr hA o)⟩
  swap
  · obtain rfl := List.mem_singleton.mp hb
    refine h3 q (fun hs ↦ H.stk_blocks hs ⟨_, List.mem_cons_self, hq⟩) fun p hp i r a1 a2 hx ↦ ?_
    rcases hlim p hp with ⟨h0, -⟩ | ⟨i', r', b1, b2, b3, c, hc, hn, b4⟩
    · omega
    · obtain rfl : i = i' := by omega
      rw [a2] at b2
      cases b2
      have hw' := (hE.map r (List.mem_of_getElem? a2)).2.1
      exact hk.own_ps H hc (b4 q ((inRange_iff hw').mpr (by omega))) hq
  rcases hlim p hp with ⟨h0, -⟩ | ⟨i', r', b1, b2, b3, c, hc, hn, b4⟩
  · omega
  · obtain rfl : i = i' := by omega
    rw [a2] at b2
    cases b2
    have hw' := (hE.map r (List.mem_of_getElem? a2)).2.1
    exact hn (live_eq hk.la (hk.own.live _ hc) (hk.own.live _ (hsub b hb)) (b4 q ((inRange_iff hw').mpr (by omega))) hq ▸ hb)

/-- The ranges of the frame as others that hold them. -/
theorem Way.norm (h : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m) (hl : (L.all fun r ↦ Nat.ble r.2 r.1 || L'.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true) :
    Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L' m := ⟨⟨h.kept, h.frame.mono hl, h.same, h.sub⟩, h.state⟩

/-- **A stretch starts** at a state. -/
theorem Way.start (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) : Way rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own f σ' lines' own [] m := ⟨Mid.start h, fun _ _ _ _ ↦ rfl⟩

/-- **Fewer blocks followed.** -/
theorem Way.less (h : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m) {own2 : List (BitVec 64 × Nat)} (h2 : ∀ b ∈ own2, b ∈ own1) :
    Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own2 f σ' lines' own L m := ⟨h.toMid.less h2, h.state⟩

/-- Two stretches that follow the same blocks. -/
theorem Way.trans_keep {m m' : MachineData} {f' : Nat} {σ'' : RtState} {lines'' : Nat → BitVec 64 × Nat} {own' : List (BitVec 64 × Nat)} (h : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f σ' lines' own L m)
    (h' : Way rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own1 f' σ'' lines'' own' L' m') : Way rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 f' σ'' lines'' own' (L ++ L') m' :=
  ⟨h.toMid.trans_keep h'.toMid, h.state.trans h'.state⟩

/-- **A word of the frame is kept.** -/
theorem Way.word {m' : MachineData} {own' : List (BitVec 64 × Nat)} (h : Way rt S σ T pool wp tb cell sc blocks ps m0 m.dmem own1 f σ' lines' own' L m') {o v : Nat} (hw : FrWord m0 o v m) (hc : clear L o = true) (ho : o + 8 ≤ frN) :
    FrWord m0 o v m' := h.frame.frWord hw hc ho

end

end

end ProverAsm.Whir.Rec.Weights
