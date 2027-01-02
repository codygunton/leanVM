module

public import ProverAsm.Whir.Rec.OpenFirst.RowVec
public import ProverAsm.Whir.Rec.Kit.Cuts
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: an opened leaf's row is found (x86-64)

- `RowCx`: what the loop over the opened leaves reads: the leaves `Q`, each once, the groups' leaves `X`, their rows `G`, and the words of the frame. `RowCx.keep`: in a later state.
- `row_find`: from directive 3817 to 3838, where R12 is the leaf's index among the groups' leaves, by a binary search that always succeeds.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- The words of the frame that the loop reads. -/
def rowW (gp rp : BitVec 64) (l n w N tag : Nat) : List (Nat × Nat) :=
  [(16, w), (40, N), (72, tag), (96, N), (128, gp.toNat), (176, (rp + BitVec.ofNat 64 (8 * (w - n))).toNat), (216, l), (360, (rp + (96#64 - BitVec.ofNat 64 (8 * n))).toNat), (368, n), (528, (rp + 24#64).toNat),
    (560, w * l), (672, n % 4), (680, 8 * n), (2024, 8 * (n / 16 * 16)), (2032, 8 * (n / 4 * 4)), (2592, n / 16 * 16), (2600, n / 4 * 4), (2608, (0 - BitVec.ofNat 64 n).toNat)]

/-- Where these words are. -/
def rowO : List Nat := [16, 40, 72, 96, 128, 176, 216, 360, 368, 528, 560, 672, 680, 2024, 2032, 2592, 2600, 2608]

/-- **What the loop reads** at a state: `R` are the held blocks that it leaves as they are, and the list of the rows goes to the block `tp`. -/
structure RowCx (ps : BitVec 64) (m0 : MachineData) (own R : List (BitVec 64 × Nat)) (sp gp rp tp : BitVec 64) (cS cX cG : Nat) (Q X G idx : Nat → Nat) (l n w N tag : Nat) (m : MachineData) : Prop where
  hQ : Has N Q sp m
  hX : Has l X gp m
  hG : Has (w * l) G rp m
  bQ : (sp, cS) ∈ R ∧ 8 * N ≤ cS
  bX : (gp, cX) ∈ R ∧ 8 * l ≤ cX
  bG : (rp, cG) ∈ R ∧ 8 * (w * l) ≤ cG
  bT : (tp, 24 * N) ∈ own ∧ (tp, 24 * N) ∉ (ps, proverStateBytes) :: R
  hR : ∀ b ∈ R, b ∈ own
  sizes : 1 ≤ n ∧ n ≤ w ∧ w ≤ 64 ∧ 1 ≤ N ∧ N ≤ 1000 ∧ 1 ≤ l ∧ l ≤ 2 ^ 28
  mono : ∀ i j, i < j → j < l → X i < X j
  mem : ∀ t < N, idx t < l ∧ X (idx t) = Q t
  words : ∀ p ∈ rowW gp rp l n w N tag, FrWord m0 p.1 p.2 m

/-- **The loop's registers** in turn `i`, before the allocation. -/
structure HeadAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (sp gp tp : BitVec 64) (l N i : Nat) (mA m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA [(0, 8)] ((ps, proverStateBytes) :: own) recFrame m
  r10 : reg m .r10 = BitVec.ofNat 64 N
  r11 : reg m .r11 = tp
  r13 : reg m .r13 = BitVec.ofNat 64 i
  rbp : reg m .rbp = sp
  rbx : reg m .rbx = BitVec.ofNat 64 l
  rdi : reg m .rdi = gp

end

public section

theorem rowW_mem {gp rp : BitVec 64} {l n w N tag : Nat} {p : Nat × Nat} (h : p ∈ rowW gp rp l n w N tag) : p.1 ∈ rowO := by
  have : (rowW gp rp l n w N tag).map (·.1) = rowO := rfl
  exact this ▸ List.mem_map_of_mem h

theorem RowCx.keep {ps : BitVec 64} {m0 m m' : MachineData} {own R own' R' : List (BitVec 64 × Nat)} {sp gp rp tp : BitVec 64} {cS cX cG : Nat} {Q X G idx : Nat → Nat} {l n w N tag : Nat} {L : List (Nat × Nat)}
    (h : RowCx ps m0 own R sp gp rp tp cS cX cG Q X G idx l n w N tag m) (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hL : (rowO.all fun o ↦ clear L o && Nat.ble (o + 8) 7832) = true)
    (hs : OwnSame ((ps, proverStateBytes) :: R) m.dmem m'.dmem) (h1 : ∀ b ∈ R, b ∈ R') (h2 : ∀ b ∈ R', b ∈ own') (h3 : (tp, 24 * N) ∈ own' ∧ (tp, 24 * N) ∉ (ps, proverStateBytes) :: R') :
    RowCx ps m0 own' R' sp gp rp tp cS cX cG Q X G idx l n w N tag m' := by
  have e : ∀ {b : BitVec 64} {c j : Nat} {F : Nat → Nat}, Has j F b m → (b, c) ∈ R ∧ 8 * j ≤ c → Has j F b m' := fun {b c j F} hh hb ↦
    hh.same fun i hi ↦ hs _ (List.mem_cons_of_mem _ hb.1) _ (inRange_lt (by show i < c; omega))
  refine ⟨e h.hQ h.bQ, e h.hX h.bX, e h.hG h.bG, ⟨h1 _ h.bQ.1, h.bQ.2⟩, ⟨h1 _ h.bX.1, h.bX.2⟩, ⟨h1 _ h.bG.1, h.bG.2⟩, h3, h2, h.sizes, h.mono, h.mem, fun p hp ↦ ?_⟩
  have := List.all_eq_true.mp hL _ (rowW_mem hp)
  simp only [Bool.and_eq_true, Nat.ble_eq] at this
  exact hf.frWord (h.words p hp) this.1 this.2

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {sp gp rp tp : BitVec 64} {cS cX cG : Nat} {Q X G idx : Nat → Nat}
  {l n w N tag i : Nat} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
  (C : RowCx ps m0 own R sp gp rp tp cS cX cG Q X G idx l n w N tag mA)
include H hAr hS hp C

local notation "Head'" => HeadAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R sp gp tp l N i mA
local notation "Go" => Eventually (step1 Host.exe)

omit hAr hS hp C in
/-- The number `i` of a held block, as a region. -/
theorem head_num {m : MachineData} (h : Head' m) {b : BitVec 64} {c j t : Nat} {F : Nat → Nat} (hb : (b, c) ∈ own ∧ 8 * j ≤ c) (hh : Has j F b mA) (ht : t < j) :
    Extra S m0 m [(b + BitVec.ofNat 64 (8 * t), 8)] ∧ InOwn own [(b + BitVec.ofNat 64 (8 * t), 8)] ∧ WordAt m.dmem (b + BitVec.ofNat 64 (8 * t) + BitVec.ofNat 64 0) 8 (F t) ∧ F t < 2 ^ 64 := by
  have hE := extra_of H h.mid.kept (es := [(b + BitVec.ofNat 64 (8 * t), 8)]) (fun r hr ↦ by
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨Nat.succ_pos 7, _, hb.1, 8 * t, rfl, by show 8 * t + 8 ≤ c; omega⟩) (List.pairwise_singleton _ _)
  have hw := h.mid.has (List.mem_cons_of_mem _ hb.1) hb.2 hh t ht
  refine ⟨hE, fun r hr ↦ ?_, ?_, hw ▸ word_lt _ _⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact ⟨_, hb.1, (part_ok h.mid.kept hb.1 (o := 8 * t) (n := 8) (by show _ ≤ c; omega) (by decide)).2.2.2.2⟩
  · rw [BitVec.add_zero]
    exact ⟨(hE.map _ List.mem_cons_self).1, hw⟩

/-- **A leaf that writes nothing** and leaves the registers. -/
theorem head_next {A : Cut2} {es : List (BitVec 64 × Nat)} {x y : BitVec 64} {rest ws : List (BitVec 64)} {lf : Leaf} {st' : MachineState} (h : Head' st.data) (hE : Extra S m0 st.data es) (hO : InOwn own es)
    (hA : Mid8At m0 es A (mg m0 mA es (x :: y :: BitVec.ofNat 64 N :: tp :: BitVec.ofNat 64 i :: sp :: BitVec.ofNat 64 l :: gp :: rest) ws))
    (hl : lf.Holds (A.envAt k (mg m0 mA es (x :: y :: BitVec.ofNat 64 N :: tp :: BitVec.ofNat 64 i :: sp :: BitVec.ofNat 64 l :: gp :: rest) ws) st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat)))
    (hw : writesWithin lf.S [] = true)
    (hg : lf.S.reg .r10 = some (.var 20) ∧ lf.S.reg .r11 = some (.var 21) ∧ lf.S.reg .r13 = some (.var 22) ∧ lf.S.reg .rbp = some (.var 23) ∧ lf.S.reg .rbx = some (.var 24) ∧ lf.S.reg .rdi = some (.var 25))
    (h14 : lf.S.reg .r14 = some (.reg .r14) := by rfl) : Head' st'.data := by
  obtain ⟨hm, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := []) H hAr h.mid hS hA hE hO (fun b hb ↦ List.mem_cons.mp hb) hl hsp (by omega) hw rfl trivial h14
  exact ⟨hm, leaf_reg hl hg.1, leaf_reg hl hg.2.1, leaf_reg hl hg.2.2.1, leaf_reg hl hg.2.2.2.1, leaf_reg hl hg.2.2.2.2.1, leaf_reg hl hg.2.2.2.2.2⟩

/-- **The binary search** ends at the leaf. -/
theorem row_search (hN : i < N) (cont : ∀ st', st'.pc = Host.addrOf (k + 3838) → Head' st'.data → reg st'.data .rax = BitVec.ofNat 64 (Q i) → reg st'.data .r12 = BitVec.ofNat 64 (idx i) → Reaches s0 st' → Go Z st') :
    ∀ (s b : Nat), 2 ≤ s → b ≤ idx i → idx i < b + s → b + s ≤ l → ∀ st, st.pc = Host.addrOf (k + 3825) → Head' st.data → reg st.data .rax = BitVec.ofNat 64 (Q i) → reg st.data .r12 = BitVec.ofNat 64 b →
      reg st.data .rcx = BitVec.ofNat 64 s → Reaches s0 st → Go Z st := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨i1, i2⟩ := C.mem i hN
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro b hs h1 h2 h3 st hpc h hax h12 hcx hr
  obtain ⟨c1, c2, c3⟩ := search_step C.mono i1 h1 h2 h3 hs
  obtain ⟨hE, hO, hw, hlt⟩ := head_num H h ⟨C.hR _ C.bX.1, C.bX.2⟩ C.hX c1
  have hQl : Q i < 2 ^ 64 := by rw [← C.hQ i hN]; exact word_lt _ _
  let es : List (BitVec 64 × Nat) := [(gp + BitVec.ofNat 64 (8 * (b + s / 2)), 8)]
  let rs : List (BitVec 64) := [BitVec.ofNat 64 (Q i), 0, BitVec.ofNat 64 N, tp, BitVec.ofNat 64 i, sp, BitVec.ofNat 64 l, gp, BitVec.ofNat 64 b, BitVec.ofNat 64 s]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (X (b + s / 2))]
  have hA : Mid8At m0 es u25 (mg m0 mA es rs ws) := rfl
  let E := u25.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = gp + BitVec.ofNat 64 (8 * (b + s / 2)) := base8' (i := 0) hA rfl
  have v26 : (NativeRustcX64.Sym.var 26).eval E = BitVec.ofNat 64 b := rfl
  have v27 : (NativeRustcX64.Sym.var 27).eval E = BitVec.ofNat 64 s := rfl
  have vh : (NativeRustcX64.Sym.bin .shr .W64 (.var 27) (.lit 1)).eval E = BitVec.ofNat 64 (s / 2) := nv_shr (n := 1) v27 (by omega) (by decide)
  have vc := nv_add vh v26
  have vs := nv_sub v27 vh (by omega)
  have hc1 := nv_lt (a := .var 40) (b := .var 18) (E := E) (x := X (b + s / 2)) (y := Q i) rfl rfl hlt hQl
  have hc2 := nv_eq (a := .var 40) (b := .var 18) (E := E) (x := X (b + s / 2)) (y := Q i) rfl rfl hlt hQl
  have hd1 := nv_lt vs (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  have hd2 := nv_eq vs (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  have next : ∀ {cs : List (SBool × Bool)} {d : Nat} {st' : MachineState}, (⟨cs, y25.S0, .at d⟩ : Leaf).Holds E k st' → Head' st'.data ∧ reg st'.data .rax = BitVec.ofNat 64 (Q i) ∧
      reg st'.data .rcx = BitVec.ofNat 64 (s - s / 2) ∧ ∃ b', reg st'.data .r12 = BitVec.ofNat 64 b' ∧ b' ≤ idx i ∧ idx i < b' + (s - s / 2) ∧ b' + (s - s / 2) ≤ l := fun {cs d st'} hl ↦ by
    have hx : reg st'.data .r12 = BitVec.ofNat 64 (if Q i < X (b + s / 2) then b else s / 2 + b) := by
      refine (leaf_reg hl rfl).trans ?_
      show (if (SBool.eval E _ && SBool.eval E _) = true then _ else _) = _
      have e1 := nv_not hc1
      have e2 := nv_not hc2
      rw [show (SBool.cmp .ult .W64 (.var 40) (.var 18)).not.eval E = _ from e1, show (SBool.cmp .eq .W64 (.var 40) (.var 18)).not.eval E = _ from e2]
      by_cases hq : Q i < X (b + s / 2)
      · rw [ite_eq_left hq, ite_eq_left (by simp; omega)]
        exact v26
      · rw [ite_eq_right hq, ite_eq_right (by simp; omega)]
        exact vc
    refine ⟨head_next H hAr hS hp C h hE hO hA hl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, leaf_reg hl (v := .var 18) rfl, (leaf_reg hl rfl).trans vs, _, hx, ?_⟩
    rw [i2] at c2 c3
    split
    · rename_i hq; have := c2 hq; omega
    · rename_i hq; have := c3 hq; omega
  refine mid_walk8 H hAr h.mid hS hp y25 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r10, h.r11, h.r13, h.rbp, h.rbx, h.rdi, hax, h12, hcx, trivial⟩
    ⟨⟨rfl, ?_⟩, trivial⟩ ⟨?_, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · show WordAt st.data.dmem (E.base 1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (X (b + s / 2))).toNat
    rw [b1, toNat64 hlt]
    exact hw
  · refine (pv_add (i := 0) (a := .var 25) (E := E) (p0 gp) (nv_mul vc 8) (n := 8 * (b + s / 2)) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · obtain ⟨a1, a2, a3, b', a4, a5, a6, a7⟩ := next hl
    have hc := (congrArg₂ and (nv_not hd1) (nv_not hd2)).symm.trans hl.2.1.1
    have hs2 : 2 ≤ s - s / 2 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      omega
    exact ih _ (by omega) b' hs2 a5 a6 a7 st' hl.2.2 a1 a2 a4 a3 hr'
  · obtain ⟨a1, a2, a3, b', a4, a5, a6, a7⟩ := next hl
    have hc := (congrArg₂ and (nv_not hd1) (nv_not hd2)).symm.trans hl.2.1.1
    have hs2 : s - s / 2 = 1 := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not] at hc
      omega
    exact cont st' hl.2.2 a1 a2 (by rw [a4]; congr 1; omega) hr'

/-- **The leaf's index is found.** -/
theorem row_find (hN : i < N) (hpc : st.pc = Host.addrOf (k + 3817)) (h : Head' st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 3838) → Head' st'.data → reg st'.data .rax = BitVec.ofNat 64 (Q i) → reg st'.data .r12 = BitVec.ofNat 64 (idx i) → Reaches s0 st' → Go Z st') : Go Z st := by
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := C.sizes
  obtain ⟨i1, i2⟩ := C.mem i hN
  obtain ⟨hE, hO, hw, hlt⟩ := head_num H h ⟨C.hR _ C.bQ.1, C.bQ.2⟩ C.hQ hN
  let es : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * i), 8)]
  let rs : List (BitVec 64) := [0, 0, BitVec.ofNat 64 N, tp, BitVec.ofNat 64 i, sp, BitVec.ofNat 64 l, gp]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (Q i)]
  have hA : Mid8At m0 es u17 (mg m0 mA es rs ws) := rfl
  let E := u17.envAt k (mg m0 mA es rs ws) st.data
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * i) := base8' (i := 0) hA rfl
  have v24 : (NativeRustcX64.Sym.var 24).eval E = BitVec.ofNat 64 l := rfl
  have c1 := nv_eq v24 (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  refine mid_walk8 H hAr h.mid hS hp y17 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.r10, h.r11, h.r13, h.rbp, h.rbx, h.rdi, trivial⟩
    ⟨⟨rfl, ?_⟩, trivial⟩ ⟨?_, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · show WordAt st.data.dmem (E.base 1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (Q i)).toNat
    rw [b1, toNat64 hlt]
    exact hw
  · refine (pv_add (i := 0) (a := .var 23) (E := E) (p0 sp) (nv_mul (a := .var 22) (x := i) (E := E) rfl 8) (n := 8 * i) (by omega)).trans ?_
    show _ = E.base 1 + 0#64
    rw [b1, BitVec.add_zero]
  · have hl1 : l = 1 := isT c1 hl.2.1.1
    exact cont st' hl.2.2 (head_next H hAr hS hp C h hE hO hA hl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 40) rfl)
      ((leaf_reg hl (v := .lit 0) rfl).trans (by show BitVec.ofNat 64 0 = _; congr 1; omega)) hr'
  · exfalso
    have h0 := (and_same (BitVec.ofNat 64 l)).symm.trans (cond_zero hl.2.1.1)
    have := congrArg BitVec.toNat h0
    rw [toNat64 (by omega)] at this
    exact absurd (show l = 0 from this) (by omega)
  · have hl1 : ¬ l = 1 := isF c1 hl.2.1.2.1
    exact row_search H hAr hS hp C hN cont l 0 (by omega) (Nat.zero_le _) (by omega) (by omega) st' hl.2.2 (head_next H hAr hS hp C h hE hO hA hl rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 40) rfl)
      (leaf_reg hl (v := .lit 0) rfl) (leaf_reg hl (v := .var 24) rfl) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
