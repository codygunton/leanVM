module

public import ProverAsm.Bus.X64.Balance.Steps.DeltaSearch

/-!
# `prove_balance`'s groups: term `t` pushed, the loop's next term

Term `t` new (2064): with room (to 2075) its slot past the entries, else `grow_one` (2069; after it 2070). Its words
written to the slot (2075 to 2085), the delta's terms `dts bs j (t + 1)`, their count stored (2085 to 2087), then the
next term (2087 to 2034) or, past the last, the delta done (2087 to 2168).

`kept_slot`: a leaf that writes the frame and an entry's slot (region 7) keeps every other entry, and the blocks of
the group and of `filled`.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (add_eq)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-- `48 + (tp + 48 t)` is `tp + 48 (t + 1)`. -/
theorem next_term (tp : BitVec 64) (t : Nat) :
    BinOp.apply .add .W64 (BitVec.ofNat 64 48) (off tp (48 * t)) = off tp (48 * (t + 1)) := by
  rw [add_eq, BitVec.add_comm]
  show off (off tp (48 * t)) 48 = _
  rw [off_off, show 48 * t + 48 = 48 * (t + 1) by omega]

/-- Term `t + 1`'s address is the terms' end only past the last. -/
theorem next_end {tp : BitVec 64} {n t : Nat} (hnw : NoWrap tp (48 * n)) (htp : tp ≠ 0) (ht : t < n) :
    off tp (48 * (t + 1)) = off tp (48 * n) ↔ t + 1 = n := by
  have h0 : 0 < tp.toNat := Nat.pos_of_ne_zero fun h => htp (BitVec.eq_of_toNat_eq h)
  unfold NoWrap at hnw
  constructor
  · intro he
    have := ofNat_inj (by omega) (by omega) (add_left_cancel (a := tp) he)
    omega
  · rintro rfl
    rfl

/-- The loop's context, term `t + 1` next. -/
theorem DeltaC.next {L1 Lf : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j t : Nat}
    (h : DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t) (ht : t + 1 < (bs.getD (j + 1) default).terms.size) :
    DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j (t + 1) :=
  ⟨h.1, h.2.1, h.2.2.1, ht, h.2.2.2.2⟩

/-- Group `j + 1`'s terms do not wrap. -/
theorem DeltaC.nowrap {L1 Lf : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} {j t : Nat}
    (h : DeltaC bks L1 Lf g d w i Ln ns p ks cap xs bs tq j t) :
    NoWrap (tq (j + 1)) (48 * (bs.getD (j + 1) default).terms.size) ∧ tq (j + 1) ≠ 0 := by
  obtain ⟨⟨hG, -, -, -, hj, -, -⟩, -⟩ := h
  obtain ⟨hlb, -, -, -, hnw⟩ := hG.2.1.2 (j + 1) hj
  obtain ⟨-, -, -, -, -, -, hp0, -⟩ := hlb.1.1
  rw [← getD_lt default hj] at hnw
  exact ⟨hnw, hp0⟩

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **A leaf that writes the frame and the slot at `b7`** (region 7, 48 bytes) keeps the bytes of `L` outside it. -/
theorem kept_slot (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H A P g st (rtRel σ0.own))
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hreg : RegOk σ0 S m0 A entryB g L) (hB : Blocks σ0 m0 σ st'.data L)
    {Sy : SState} (hm : Match (A.envAt k g st.data) Sy st'.data) (hw : writesWithin Sy (limOf Sy) = true)
    (hl : LimOk A entryB (limOf Sy) = true)
    (h7 : (limOf Sy).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 48))) = true) {b7 : BitVec 64}
    (hb7 : (A.regions g)[7]? = some (b7, 48)) {q : BitVec 64} (hq : InBlk L q)
    (hout : q.toNat < b7.toNat ∨ b7.toNat + 48 ≤ q.toNat) : st'.data.dmem.get? q = st.data.dmem.get? q :=
  kept_out h hS hA hreg hB hm hw hl hq fun r hr hr0 b sz hb hin => by
    have := List.all_eq_true.mp h7 r hr
    simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨he, hle⟩ := this.resolve_left hr0
    rw [he, hb7, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    omega

omit [Host] in
/-- **The bytes outside an entry's slot** `e` of the delta's block: the other entries', and those of `Lf` and `L1`. -/
theorem out_slot {Ld Lf L1 : List (BitVec 64 × Nat)} {d : DataMem} {tp : BitVec 64} {tc : Nat} {ts : Array Term}
    (hD : DeltaT Ld d tp tc ts) (hpr : (Ld ++ Lf ++ L1).Pairwise fun x y => Apart x.1 x.2 y.1 y.2)
    (hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2) {e : Nat} (he : e < tc) :
    (∀ q, (InBlk Lf q ∨ InBlk L1 q) →
      q.toNat < (off tp (48 * e)).toNat ∨ (off tp (48 * e)).toNat + 48 ≤ q.toNat) ∧
    ∀ e' < tc, e' ≠ e → ∀ o < 48, (off tp (48 * e') + BitVec.ofNat 64 o).toNat < (off tp (48 * e)).toNat ∨
      (off tp (48 * e)).toNat + 48 ≤ (off tp (48 * e') + BitVec.ofNat 64 o).toNat := by
  obtain ⟨-, h48, hb, -⟩ := hD
  rcases hb with ⟨h0, -⟩ | ⟨-, rfl, -⟩
  · omega
  have hw0 := hnw (tp, 48 * tc) (by simp)
  unfold NoWrap at hw0
  dsimp only at hw0
  have ho : ∀ e' < tc, (off tp (48 * e')).toNat = tp.toNat + 48 * e' := fun e' he' => off_toNat (by omega)
  refine ⟨fun q hq => ?_, fun e' he' hne o hoo => ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ : ∃ x ∈ Lf ++ L1, x.1.toNat ≤ q.toNat ∧ q.toNat < x.1.toNat + x.2 := by
      rcases hq with ⟨x, hx, h1, h2⟩ | ⟨x, hx, h1, h2⟩ <;> exact ⟨x, by simp [hx], h1, h2⟩
    rw [List.singleton_append, List.cons_append] at hpr
    have hap := (List.pairwise_cons.mp hpr).1 x hx
    unfold Apart at hap
    dsimp only at hap
    rw [ho e he]
    omega
  · rw [ho e he, toNat_add_ofNat _ _ (by rw [ho e' he']; omega), ho e' he']
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt <;> omega

omit [Host] in
/-- The delta's terms with `u` pushed, from the old entries kept and `u` at the slot past them. -/
theorem DeltaT.push {Ld : List (BitVec 64 × Nat)} {d d' : DataMem} {tp : BitVec 64} {tc : Nat} {ts : Array Term}
    (h : DeltaT Ld d tp tc ts) (hn : ts.size < tc) {u : Term} (hu : TermAt d' (off tp (48 * ts.size)) u)
    (hk : ∀ e < ts.size, ∀ o < 48, d'.get? (off tp (48 * e) + BitVec.ofNat 64 o) =
      d.get? (off tp (48 * e) + BitVec.ofNat 64 o)) : DeltaT Ld d' tp tc (ts.push u) := by
  obtain ⟨hs, h48, hb, ht⟩ := h
  refine ⟨by simp; omega, h48, hb, fun e he => ?_⟩
  rw [Array.size_push] at he
  rcases Nat.lt_or_ge e ts.size with hlt | hge
  · rw [Array.getElem_push_lt hlt]
    exact term_move (ht e hlt) fun o ho => hk e hlt o ho
  · obtain rfl : e = ts.size := by omega
    rw [Array.getElem_push_eq]
    exact hu

omit [Host] in
/-- **Term `t` new, `dts bs j (t + 1)`**: `dts bs j t` with it pushed. -/
theorem dts_push {bs : List LeafBlock} {j t : Nat} (ht : t < (bs.getD (j + 1) default).terms.size)
    (h : ∀ k (hk : k < (dts bs j t).size), (dts bs j t)[k].1 ≠ (uT bs j t).1) :
    dts bs j (t + 1) = (dts bs j t).push (uT bs j t) := by
  rw [dts_succ ht, addTerm_push h]

omit [Host] in
/-- The ghosts `l2075_2085` keeps. -/
theorem keep2075 : ((deltaCG ++ [1034, 1035, 1036]).all fun q => !([31, 32, 33]).contains q) = true := by decide

/-- **Term `t`'s words written** (2075 to 2085): the delta's terms `dts bs j (t + 1)`, `t` pushed. -/
theorem e2075_2085 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2075
      (BaseB rt S σ0 m0 a c2075 (Q2075 bks i j t)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c2075 l2075_2085 lf = true) {st' : MachineState}
    (hl : lf.Holds (c2075.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c2085 (BaseB rt S σ0 m0 a c2085 (Q2085 bks i j t))
      (gOf (sigmaOf c2075 c2085 lf.S) (c2075.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hws := leafOk_edge_ws hok
  have hrsA : c2075.rs = rsF ++ [(119, 48)] := rfl
  have hrs : c2085.rs = rsF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs (by decide) (by decide) (List.append_nil _).symm hok hl
    fun σ L hs' hreg hq => ?_
  obtain ⟨⟨w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, hL, hC, hV, hcf, hsw, h34, h33, hnew⟩, hlt, h40,
    h41, h119⟩ := hq
  subst hL
  have hB := hs'.2.2.1
  have hnw : ∀ x ∈ Ld ++ Lf ++ L1, NoWrap x.1 x.2 := fun x hx => (hB.2 x hx).2.1.2.1
  obtain ⟨hD, h36⟩ := hV
  have hn64 : (dts bs j t).size < 2 ^ 64 := by have := hD.2.1; have := hD.1; omega
  rw [h33, toNat_ofNat_lt hn64] at hlt h41 h119
  have hb7 : (c2075.regions g)[7]? = some (off (g 1035) (48 * (dts bs j t).size), 48) := by
    rw [region7 hrsA, h119]
  have h7 : (limOf lf.S).all (fun r => r.1 == 0 || (r.1 == 7 && decide (r.2.2 ≤ 48))) = true := by
    rw [show limOf lf.S = lf.S.mem.map (fun w => (w.r, w.off, w.off + w.n)) from rfl, hws]
    decide
  have hkept := fun q hq hout => kept_slot h hS hA hreg hB hl.1 hw hlim h7 hb7 (q := q) hq hout
  obtain ⟨hout1, hout2⟩ := out_slot hD hB.1 hnw hlt
  have hk1 : ∀ q, InBlk L1 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hkept q (inBlk3 (.inr (.inr hq))) (hout1 q (.inr hq))
  have hkf : ∀ q, InBlk Lf q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hkept q (inBlk3 (.inr (.inl hq))) (hout1 q (.inl hq))
  -- term `t`'s words, the newest writes
  have hwN : ∀ x ∈ lf.S.mem, Newest lf.S.mem x = true := fun x hx => by
    rw [hws] at hx ⊢
    revert x
    decide
  have hb7e : (c2075.envAt k g st.data).regions[7]? = some (off (g 1035) (48 * (dts bs j t).size), 48) := hb7
  have u : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 48 → ⟨7, o, 8, v⟩ ∈ lf.S.mem →
      UsizeAt st'.data.dmem (off (off (g 1035) (48 * (dts bs j t).size)) o) (v.eval (c2075.envAt k g st.data)).toNat :=
    fun ho hv => usize_w hl.1 hb7e ho (hwN _ hv)
  have hmem : ∀ x ∈ [(⟨7, 40, 8, .var 1002⟩ : Write), ⟨7, 32, 8, .var 1008⟩, ⟨7, 24, 8, .var 1004⟩,
      ⟨7, 16, 8, .var 31⟩, ⟨7, 8, 8, .var 35⟩, ⟨7, 0, 8, .var 32⟩], x ∈ lf.S.mem := fun x hx => by
    rw [hws]; exact hx
  have hcl : ∀ q < 3, limbW (uT bs j t).2 q < 2 ^ 64 := fun q _ => limbW_lt _ q
  obtain ⟨c0, c1, c2⟩ := hcf
  have hu : TermAt st'.data.dmem (off (g 1035) (48 * (dts bs j t).size)) (uT bs j t) := by
    have h0 := u (o := 0) (v := .var 32) (by decide) (hmem _ (by simp))
    rw [off, BitVec.add_zero] at h0
    refine term_of_words (s := (uT bs j t).1) (c := (uT bs j t).2) hsw h0
      (u (o := 8) (v := .var 35) (by decide) (hmem _ (by simp)))
      (u (o := 16) (v := .var 31) (by decide) (hmem _ (by simp))) fun q hq => ?_
    interval_cases q
    · have := u (o := 24) (v := .var 1004) (by decide) (hmem _ (by simp))
      rwa [show (Sym.var 1004).eval (c2075.envAt k g st.data) = g 1004 from rfl, c0,
        toNat_ofNat_lt (hcl 0 (by decide))] at this
    · have := u (o := 32) (v := .var 1008) (by decide) (hmem _ (by simp))
      rwa [show (Sym.var 1008).eval (c2075.envAt k g st.data) = g 1008 from rfl, c1,
        toNat_ofNat_lt (hcl 1 (by decide))] at this
    · have := u (o := 40) (v := .var 1002) (by decide) (hmem _ (by simp))
      rwa [show (Sym.var 1002).eval (c2075.envAt k g st.data) = g 1002 from rfl, c2,
        toNat_ofNat_lt (hcl 2 (by decide))] at this
  have hD' : DeltaT Ld st'.data.dmem (g 1035) (g 1034).toNat (dts bs j (t + 1)) := by
    rw [dts_push hC.2.2.2.1 hnew]
    refine hD.push hlt hu fun e he o ho => ?_
    have hle : e < (g 1034).toNat := by omega
    refine hkept _ (inBlk3 (.inl ((hD.entry (fun x hx => hnw x (by simp [hx])) hle).byte ?_ ho)))
      (hout2 e hle (by omega) o ho)
    obtain ⟨-, h48, hb, -⟩ := hD
    unfold NoWrap
    rcases hb with ⟨h0, -⟩ | ⟨-, rfl, -⟩
    · omega
    · have := hnw (g 1035, 48 * (g 1034).toNat) (by simp)
      unfold NoWrap at this
      dsimp only at this
      rw [off_toNat (by omega)]
      omega
  set g' := gOf (sigmaOf c2075 c2085 lf.S) (c2075.envAt k g st.data) with hg'
  have gv : ∀ q, g' q = (sv [(31, .var 40), (32, .bin .add .W64 (.var 33) (.lit 1)), (33, .var 34)] q).eval
      (c2075.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hkp : ∀ q ∈ deltaCG ++ [1034, 1035, 1036], g' q = g q := keepG hσ _ keep2075
  have hsz : (dts bs j (t + 1)).size = (dts bs j t).size + 1 := by
    rw [dts_push hC.2.2.2.1 hnew, Array.size_push]
  exact ⟨(reg0 (L := Ld ++ Lf ++ L1) hrs).1, (reg0 (L := Ld ++ Lf ++ L1) hrs).2, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, rfl,
    hC.keep (fun q hq => hkp q (List.mem_append_left _ hq)) (fun x hx => hnw x (by simp [hx])) hk1 hkf,
    by rw [hkp 1035 (by simp), hkp 1034 (by simp)]; exact hD',
    by rw [gv 31, hkp 1035 (by simp)]; exact h40,
    by rw [gv 32, hsz]; show BinOp.apply .add .W64 (g 33) (BitVec.ofNat 64 1) = _; rw [h33, add1],
    by rw [gv 33]; exact h34⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
