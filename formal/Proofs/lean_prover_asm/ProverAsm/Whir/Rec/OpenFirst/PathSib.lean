module

public import ProverAsm.Whir.Rec.OpenFirst.PathToks
public import ProverAsm.Whir.Rec.OpenFirst.PathKit
public import ProverAsm.Whir.Rec.OpenFirst.PathModel
import all ProverAsm.Whir.Rec.OpenFirst.PathDrop
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: the searches among the known nodes and the groups (x86-64)

- `LevN`, `SibAt`: the frame's words of a level, and the state in the loop over its nodes. `SibRegs`: the registers.
- `find_node` (4064 to 4074): a binary search of a node among the known nodes. `find_group` (4089 to 4109): of its group among the opened ones.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt setAt_ne
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The numbers of a level**: level `l` has `K` known nodes, `e` is their end; `w` is the cut's distance, `tb` and `lb` the numbers of the tree's and the local tree's nodes below the level, `ms` the mask of a group. -/
structure LevN where
  (l K w tb lb ms : Nat)
  e : BitVec 64

/-- The level's words of the frame. -/
def LevN.words (N : LevN) : List (Nat × Nat) := [(16, N.l), (96, N.K), (560, N.e.toNat), (40, N.w), (224, N.tb), (128, N.lb), (176, N.ms), (360, 8 * N.K)]

def levO : List Nat := [16, 96, 560, 40, 224, 128, 176, 360]

/-- **The state in the loop over a level's nodes.** -/
structure SibAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (own1 : List (BitVec 64 × Nat)) (P : PathN) (mS : MachineData) (N : LevN) (ks : List Nat) (σ' : RtState) (tp : BitVec 64) (tc : Nat) (ts : List (BitVec 64 × List UInt8)) (m : MachineData) : Prop where
  path : PathAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS recFrame [] σ' tp tc ts ks m
  lev : ∀ p ∈ N.words, FrWord m0 p.1 p.2 m

/-- The registers of that loop; `v` is R15. -/
structure SibRegs (m0 : MachineData) (P : PathN) (N : LevN) (v : BitVec 64) (m : MachineData) : Prop where
  rbp : reg m .rbp = P.sp
  r8 : reg m .r8 = BitVec.ofNat 64 N.K
  r10 : reg m .r10 = BitVec.ofNat 64 P.c
  r15 : reg m .r15 = v
  r9 : reg m .r9 = N.e
  rsi : reg m .rsi = fr m0 3136

end

public section

theorem LevN.mem {N : LevN} {p : Nat × Nat} (h : p ∈ N.words) : p.1 ∈ levO := by
  have : N.words.map (·.1) = levO := rfl
  exact this ▸ List.mem_map_of_mem h

/-- The next start of a binary search. -/
theorem ite_next [Host] {E : Env} {X : NativeRustcX64.Sym} {s b y x : Nat} (h25 : (NativeRustcX64.Sym.var 25).eval E = BitVec.ofNat 64 s) (h24 : (NativeRustcX64.Sym.var 24).eval E = BitVec.ofNat 64 b) (h40 : (NativeRustcX64.Sym.var 40).eval E = BitVec.ofNat 64 y)
    (hX : X.eval E = BitVec.ofNat 64 x) (hs : s < 2 ^ 32) (hy : y < 2 ^ 64) (hx : x < 2 ^ 64) :
    (NativeRustcX64.Sym.ite (.and (.not (.cmp .ult .W64 (.var 40) X)) (.not (.cmp .eq .W64 (.var 40) X))) (.var 24) (.bin .add .W64 (.bin .shr .W64 (.var 25) (.lit 1)) (.var 24))).eval E = BitVec.ofNat 64 (if x < y then b else b + s / 2) := by
  have c1 := nv_not (nv_lt h40 hX hy hx)
  have c2 := nv_not (nv_eq h40 hX hy hx)
  have vc := nv_add (nv_shr (n := 1) h25 (by omega) (by decide)) h24
  show (if (SBool.eval E _ && SBool.eval E _) = true then _ else _) = _
  rw [show (SBool.cmp .ult .W64 (.var 40) X).not.eval E = _ from c1, show (SBool.cmp .eq .W64 (.var 40) X).not.eval E = _ from c2]
  by_cases hq : x < y
  · rw [ite_eq_left hq, ite_eq_left (by simp; omega)]
    exact h24
  · rw [ite_eq_right hq, ite_eq_right (by simp; omega)]
    exact vc.trans (by rw [Nat.pow_one, Nat.add_comm])

/-- The next length of a binary search, and the test that it goes on. -/
theorem len_next [Host] {E : Env} {s : Nat} (h25 : (NativeRustcX64.Sym.var 25).eval E = BitVec.ofNat 64 s) (hs : s < 2 ^ 32) (h2 : 2 ≤ s) :
    (NativeRustcX64.Sym.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 25) (.lit 1))).eval E = BitVec.ofNat 64 (s - s / 2) ∧
      (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 25) (.lit 1))) (.lit 1))) (.not (.cmp .eq .W64 (.bin .sub .W64 (.var 25) (.bin .shr .W64 (.var 25) (.lit 1))) (.lit 1)))).eval E = decide (2 ≤ s - s / 2) := by
  have vs := nv_sub h25 (nv_shr (n := 1) h25 (by omega) (by decide)) (by omega)
  rw [Nat.pow_one] at vs
  have c1 := nv_not (nv_lt vs (b := .lit 1) (y := 1) rfl (by omega) (by decide))
  have c2 := nv_not (nv_eq vs (b := .lit 1) (y := 1) rfl (by omega) (by decide))
  refine ⟨vs, ?_⟩
  show (SBool.eval E _ && SBool.eval E _) = _
  rw [c1, c2, ← Bool.decide_and, decide_eq_decide]
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {N : LevN} {tp v : BitVec 64} {tc : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat}
  {k x gr : Nat} {s0 : MachineState} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
include H hAr hS hp

local notation "Sib'" => SibAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS N ks σ' tp tc ts
local notation "Go" => Eventually (step1 Host.exe)

omit H hAr hS hp in
theorem SibAt.lev_keep {m m' : MachineData} {L : List (Nat × Nat)} (h : ∀ p ∈ N.words, FrWord m0 p.1 p.2 m) (hf : FrSame m0 recFrame (recFrame + 8 + 8) L m.dmem m'.dmem) (hL : (levO.all fun o ↦ clear L o) = true) :
    ∀ p ∈ N.words, FrWord m0 p.1 p.2 m' := fun p hp ↦ by
  have h1 := List.all_eq_true.mp hL _ (LevN.mem hp)
  have h2 := List.all_eq_true.mp (show (levO.all fun o ↦ Nat.ble (o + 8) 7832) = true by decide) _ (LevN.mem hp)
  exact hf.frWord (h p hp) h1 (Nat.le_of_ble_eq_true h2)

omit hp in
/-- The leaf of a walk that writes nothing. -/
theorem SibAt.leaf {es : List (BitVec 64 × Nat)} {A : Cut2} {g : Nat → BitVec 64} {st st' : MachineState} (h : Sib' st.data) (hc : 8 * ks.length ≤ P.cS) (hA : Mid8At m0 es A g) (hE : Extra S m0 st.data es)
    (hO : InOwn ([] ++ (tokBs ts ++ (tp, 24 * tc) :: (P.sp, P.cS) :: own1)) es) {lf : Leaf} (hl : lf.Holds (A.envAt k g st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat)))
    (hw : writesWithin lf.S [] = true) (h14 : lf.S.reg .r14 = some (.reg .r14)) : Sib' st'.data ∧ FrSame m0 recFrame (recFrame + 8 + 8) [] st.data.dmem st'.data.dmem := by
  obtain ⟨h1, hf, -⟩ := h.path.leaf (f' := recFrame) (o := 8) (lim := []) H hAr hS hc hA hE hO hl hsp (by omega) hw rfl rfl trivial h14
  exact ⟨⟨h1, SibAt.lev_keep h.lev hf rfl⟩, hf⟩

/-- **The search of node `x` among the known nodes.** -/
theorem find_node (hK : N.K = ks.length) (hfew : N.K ≤ 2 ^ 31) (hc : 8 * ks.length ≤ P.cS) (mono : ∀ i j, i < j → j < ks.length → ks.getD i 0 < ks.getD j 0) (hx : x < 2 ^ 64)
    (cont : ∀ st' b, st'.pc = Host.addrOf (k + 4074) → Sib' st'.data → SibRegs m0 P N v st'.data → b < ks.length → (∀ j < ks.length, ks.getD j 0 = x → j = b) → reg st'.data .rbx = BitVec.ofNat 64 x → reg st'.data .rcx = BitVec.ofNat 64 b → Reaches s0 st' → Go Z st') :
    ∀ (s b : Nat), 2 ≤ s → b + s ≤ ks.length → (∀ j < ks.length, ks.getD j 0 = x → b ≤ j ∧ j < b + s) → ∀ st, st.pc = Host.addrOf (k + 4064) → Sib' st.data → SibRegs m0 P N v st.data → reg st.data .rbx = BitVec.ofNat 64 x → reg st.data .rcx = BitVec.ofNat 64 b →
      reg st.data .rax = BitVec.ofNat 64 s → Reaches s0 st → Go Z st := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro b hs h1 h2 st hpc h hg hbx hcx hax hr
  obtain ⟨c1, c2⟩ := search_any mono hs h1 h2
  obtain ⟨-, m2, -, -⟩ := h.path.mem
  have hk := h.path.kept
  obtain ⟨hE, hO⟩ := one_part H hk m2 (o := b + s / 2) (c := 1) (by omega) (by decide)
  obtain ⟨w1, l1⟩ := num_word hk m2 hc h.path.nums (j := b + s / 2) (by omega) (o := b + s / 2) (i := 0) rfl
  let es : List (BitVec 64 × Nat) := [(P.sp + BitVec.ofNat 64 (8 * (b + s / 2)), 8 * 1)]
  let rs : List (BitVec 64) := [P.sp, BitVec.ofNat 64 N.K, BitVec.ofNat 64 P.c, v, N.e, BitVec.ofNat 64 x, BitVec.ofNat 64 b, BitVec.ofNat 64 s]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (ks.getD (b + s / 2) 0)]
  have hA : Mid8At m0 es p4064 (mg m0 st.data es rs ws) := rfl
  let E := p4064.envAt k (mg m0 st.data es rs ws) st.data
  have b1 : E.base 1 = P.sp + BitVec.ofNat 64 (8 * (b + s / 2)) := base8' (i := 0) hA rfl
  have v25 : (NativeRustcX64.Sym.var 25).eval E = BitVec.ofNat 64 s := rfl
  have v24 : (NativeRustcX64.Sym.var 24).eval E = BitVec.ofNat 64 b := rfl
  have vc := nv_add (nv_shr (n := 1) v25 (by omega) (by decide)) v24
  obtain ⟨vs, cs⟩ := len_next v25 (by omega) hs
  have vi := ite_next (X := .var 23) (y := ks.getD (b + s / 2) 0) (x := x) v25 v24 rfl rfl (by omega) l1 hx
  have al1 : (pw (.var 18) (.bin .add .W64 (.bin .shr .W64 (.var 25) (.lit 1)) (.var 24))).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [b1]
    exact (pw_eval (E := E) (sp := P.sp) (x := b + s / 2) rfl (vc.trans (by rw [Nat.pow_one, Nat.add_comm]))).trans (at0 _)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4064 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hg.rbp, hg.r8, hg.r10, hg.r15, hg.r9, hbx, hcx, hax, trivial⟩
    ⟨⟨rfl, b1.symm ▸ w1⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals
    obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h hc hA hE hO hl rfl rfl rfl
    have hg' : SibRegs m0 P N v st'.data := ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, leaf_reg hl (v := .var 20) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 22) rfl, (leaf_reg hl (v := .reg .rsi) rfl).trans hg.rsi⟩
  · have hn := isT cs hl.2.1.1
    exact ih (s - s / 2) (by omega) _ hn c1 c2 st' hl.2.2 h' hg' (leaf_reg hl (v := .var 23) rfl) ((leaf_reg hl rfl).trans vi) ((leaf_reg hl rfl).trans vs) hr'
  · have hn := isF cs hl.2.1.1
    exact cont st' _ hl.2.2 h' hg' (by omega) (fun j hj e ↦ by have := c2 j hj e; omega) (leaf_reg hl (v := .var 23) rfl) ((leaf_reg hl rfl).trans vi) hr'

/-- The registers of the search among the groups; the group is `gr`. -/
abbrev GrRegs (P : PathN) (N : LevN) (v : BitVec 64) (x gr : Nat) (m : MachineData) : Prop :=
  reg m .rbp = P.sp ∧ reg m .r15 = v ∧ reg m .rbx = BitVec.ofNat 64 x ∧ reg m .rax = BitVec.ofNat 64 gr ∧ reg m .r8 = P.wp ∧ reg m .r9 = BitVec.ofNat 64 N.w

/-- **The search of group `gr` among the opened groups.** -/
theorem find_group {cG : Nat} (hfew : P.g ≤ 2 ^ 31) (hc : 8 * ks.length ≤ P.cS) (hwp : (P.wp, cG) ∈ own1) (hcG : 8 * P.g ≤ cG) (hgs : Has P.g P.gs P.wp mS) (mono : ∀ i j, i < j → j < P.g → P.gs i < P.gs j) (hx : gr < 2 ^ 64)
    (cont : ∀ st' b, st'.pc = Host.addrOf (k + 4109) → Sib' st'.data → GrRegs P N v x gr st'.data → b < P.g → (∀ j < P.g, P.gs j = gr → j = b) → reg st'.data .rcx = BitVec.ofNat 64 b → Reaches s0 st' → Go Z st') :
    ∀ (s b : Nat), 2 ≤ s → b + s ≤ P.g → (∀ j < P.g, P.gs j = gr → b ≤ j ∧ j < b + s) → ∀ st, st.pc = Host.addrOf (k + 4089) → Sib' st.data → GrRegs P N v x gr st.data → reg st.data .rcx = BitVec.ofNat 64 b →
      reg st.data .rdx = BitVec.ofNat 64 s → Reaches s0 st → Go Z st := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro b hs h1 h2 st hpc h hg hcx hdx hr
  obtain ⟨c1, c2⟩ := search_any mono hs h1 h2
  obtain ⟨-, -, m3, -⟩ := h.path.mem
  have m2 := m3 _ hwp
  have hk := h.path.kept
  have hn : Has P.g P.gs P.wp st.data := hgs.same fun i hi ↦ h.path.same _ (List.mem_cons_of_mem _ hwp) _ (inRange_lt (by show i < cG; omega))
  obtain ⟨hE, hO⟩ := one_part H hk m2 (o := b + s / 2) (c := 1) (by omega) (by decide)
  obtain ⟨w1, l1⟩ := num_word hk m2 hcG hn (j := b + s / 2) (by omega) (o := b + s / 2) (i := 0) rfl
  let es : List (BitVec 64 × Nat) := [(P.wp + BitVec.ofNat 64 (8 * (b + s / 2)), 8 * 1)]
  let rs : List (BitVec 64) := [P.sp, 0, 0, v, 0, BitVec.ofNat 64 x, BitVec.ofNat 64 b, BitVec.ofNat 64 s, BitVec.ofNat 64 gr, P.wp, BitVec.ofNat 64 N.w]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (P.gs (b + s / 2))]
  have hA : Mid8At m0 es p4089 (mg m0 st.data es rs ws) := rfl
  let E := p4089.envAt k (mg m0 st.data es rs ws) st.data
  have b1 : E.base 1 = P.wp + BitVec.ofNat 64 (8 * (b + s / 2)) := base8' (i := 0) hA rfl
  have v25 : (NativeRustcX64.Sym.var 25).eval E = BitVec.ofNat 64 s := rfl
  have v24 : (NativeRustcX64.Sym.var 24).eval E = BitVec.ofNat 64 b := rfl
  have vc := nv_add (nv_shr (n := 1) v25 (by omega) (by decide)) v24
  obtain ⟨vs, cs⟩ := len_next v25 (by omega) hs
  have vi := ite_next (X := .var 26) (y := P.gs (b + s / 2)) (x := gr) v25 v24 rfl rfl (by omega) l1 hx
  have al1 : (pw (.var 27) (.bin .add .W64 (.bin .shr .W64 (.var 25) (.lit 1)) (.var 24))).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [b1]
    exact (pv_add (i := 0) (a := .var 27) (E := E) (p0 P.wp) (nv_mul (vc.trans (by rw [Nat.pow_one, Nat.add_comm])) 8) (n := 8 * (b + s / 2)) (by omega)).trans (at0 _)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4089 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hg.1, hg.2.1, hg.2.2.1, hcx, hdx, hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, trivial⟩
    ⟨⟨rfl, b1.symm ▸ w1⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals
    obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h hc hA hE hO hl rfl rfl rfl
    have hg' : GrRegs P N v x gr st'.data := ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 23) rfl, leaf_reg hl (v := .var 26) rfl, leaf_reg hl (v := .var 27) rfl, leaf_reg hl (v := .var 28) rfl⟩
  · have hn := isT cs hl.2.1.1
    exact ih (s - s / 2) (by omega) _ hn c1 c2 st' hl.2.2 h' hg' ((leaf_reg hl rfl).trans vi) ((leaf_reg hl rfl).trans vs) hr'
  · have hn := isF cs hl.2.1.1
    exact cont st' _ hl.2.2 h' hg' (by omega) (fun j hj e ↦ by have := c2 j hj e; omega) ((leaf_reg hl rfl).trans vi) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
