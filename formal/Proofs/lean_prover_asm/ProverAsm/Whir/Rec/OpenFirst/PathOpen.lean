module

public import ProverAsm.Whir.Rec.OpenFirst.PathTree
public import ProverAsm.Whir.Rec.OpenFirst.Packet
import ProverAsm.Whir.Rec.OpenFirst.PathStart
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: from the rows' list to all tokens (x86-64)

- `pathOf`: the numbers of the loop over the levels. `levels_cx`: what it reads is in memory.
- `tokens_listed`: from directive 3977 to 4284, where the list has the model's tokens.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverAsm.Runtime hiding digestBytes
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.OpenFirst.Order (sortedOnce)
open ProverAsm.Model.Merkle (flatStart openTokens openLevel CutTree)
open ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Protocol.KeccakHash (digestBytes)

set_option linter.unusedSectionVars false

@[expose] public section

/-- The numbers of the loop over the levels. -/
def pathOf (a : RecArgs) (qs : List Nat) (sp lp wp tag : BitVec 64) : PathN where
  sp := sp
  np := a.dataBufs.nodes
  lp := lp
  wp := wp
  pv := a.ps
  tag := tag
  c := cutOf (dom a)
  h := dom a
  n := (leaves a qs).length
  g := (groupsOf a qs).length
  nl := (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length
  fl := flatStart (leaves a qs).length (cutOf (dom a))
  cS := 8 * qs.length
  gs := fun i ↦ (groupsOf a qs).getD i 0

/-- The rows' tokens: their blocks `bs` and their bytes. -/
def rowToks (a : RecArgs) (qs : List Nat) (bs : Nat → BitVec 64) : List (BitVec 64 × List UInt8) :=
  (List.range (sortedOnce qs).length).map fun t ↦ (bs t, (rowK a ((sortedOnce qs).getD t 0)).flatMap K.toBytes)

/-- **All tokens of the opening.** -/
def tokensOf (a : RecArgs) (qs : List Nat) : List (List UInt8) := openTokens (2 ^ dom a) qs (nodeOf a qs) (rowK a)

/-- The blocks that stay over the levels. -/
def restBs (a : RecArgs) (qs : List Nat) (lp wp vp rp gp : BitVec 64) (wc rc gc : Nat) (own : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc ++ own

end

public section

/-- The operand of the `tzcnt` is frame word 520. -/
private theorem tz_read : q3977.S0.readRM tzSrc = some (.var (1000 + 520)) := by decide +kernel

theorem rowBytes_len (a : RecArgs) (q : Nat) : ((rowK a q).flatMap K.toBytes).length = 8 * a.nLanes := by
  rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]
  simp [rowK]

theorem news_toks (c : Nat) (bs : Nat → BitVec 64) (f : Nat → List UInt8) (hf : ∀ t, (f t).length = c) : ∀ N, news c bs N = tokBs ((List.range N).map fun t ↦ (bs t, f t))
  | 0 => rfl
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.map_singleton, tokBs_snoc, ← news_toks c bs f hf N, hf]
    rfl

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ1 σ' : RtState} {T : Nat} {pool wp' tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 mQ : MachineData} {own : List (BitVec 64 × Nat)} {k : Nat} {qs : List Nat} {v2 gc rc wc qc : Nat} {qp gp rp vp wp lp sp tp : BitVec 64} {bs : Nat → BitVec 64} {lines : Nat → BitVec 64 × Nat} {s0 st : MachineState}
  {Z : MachineState → Prop}

/-- The tree's nodes are in a held block. -/
theorem nodes_held (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hC : OpenCx a m0 mQ own qp qc qs) :
    ∃ cN, (a.dataBufs.nodes, cN) ∈ own ∧ 32 * (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length ≤ cN := by
  obtain ⟨h1, -⟩ := zero_bufs hE hC.opened
  obtain ⟨⟨n, hn, hm⟩, -, -⟩ := h1 (a.dataBufs.nodes, 32 * (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length) (by simp [zeroBufs])
  exact ⟨n, hm, hn⟩

/-- **What the loop over the levels reads is in memory.** -/
theorem levels_cx {tag : BitVec 64} {m : MachineData} (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hC : OpenCx a m0 mQ own qp qc qs)
    (hdig : BytesAt mQ.dmem a.dataBufs.nodes ((cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).flatMap digestBytes)) (hs : OwnSame own mQ.dmem m.dmem)
    (hwp : UsizesAt m.dmem wp (groupsOf a qs)) (hwc : (groupsOf a qs).length ≤ wc) (hloc : LocalAt a qs lp m.dmem) :
    LevelsCx (restBs a qs lp wp vp rp gp wc rc gc own) (pathOf a qs sp lp wp tag) m qs (nodeOf a qs) := by
  obtain ⟨d1, d2, -⟩ := dom_facts hE
  have hfew := hC.few
  have hg1 := groups_pos (a := a) hC.some
  have hg2 := groups_few (a := a) (qs := qs)
  have hn := leaves_length (a := a) (qs := qs)
  have hcc := cut_cases a
  obtain ⟨cN, n1, n2⟩ := nodes_held hE hC
  have hdig' : BytesAt m.dmem a.dataBufs.nodes ((cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).flatMap digestBytes) := fun i hi ↦ by
    rw [← hdig i hi]
    rw [ProverAsm.Commit.X64.Finish.length_flatMap_digest] at hi
    exact hs (a.dataBufs.nodes, cN) n1 _ (inRange_lt' (by omega))
  have hln : (leaves a qs).length ≤ 16000 := by
    rw [hn]
    rcases hcc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  have hfl : flatStart (leaves a qs).length (cutOf (dom a)) ≤ 2 * (leaves a qs).length := Nat.sub_le _ _
  have hnl : (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length ≤ 2 ^ 41 := by
    rw [cut_len (by omega)]
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show dom a + 1 - cutOf (dom a) ≤ 41 by omega)
    omega
  have msub : ∀ b ∈ own, b ∈ restBs a qs lp wp vp rp gp wc rc gc own := fun b hb ↦ List.mem_append_right _ hb
  have mg : (wp, 8 * wc) ∈ restBs a qs lp wp vp rp gp wc rc gc own := List.mem_append_left _ (List.mem_append_right _ (by simp [openBs]))
  exact {
    h := ⟨d1, by show dom a ≤ 39; omega, by show cutOf (dom a) ≤ 8; omega, by show cutOf (dom a) ≤ dom a; omega⟩
    n := by show (leaves a qs).length ≤ 2 ^ 40; omega
    some := hC.some
    few := hfew
    cap := Nat.le_refl _
    lt := hC.range
    tree := ⟨cN, msub _ n1, n2, hnl⟩
    up := fun l hl hc p hp ↦ tree_digest (qs := qs) hdig' hl hc (hC.range p hp)
    loc := fun hc ↦ by
      have hc : 0 < cutOf (dom a) := hc
      refine ⟨⟨hg1, by show (groupsOf a qs).length ≤ 1000; omega, by show flatStart _ _ ≤ 2 ^ 41; omega⟩, ⟨_, List.mem_append_left _ (List.mem_append_left _ ?_), Nat.le_refl _⟩, ⟨_, mg, by show 8 * (groupsOf a qs).length ≤ 8 * wc; omega⟩, usizesAt_has hwp, ?_⟩
      · unfold localBs
        rw [ite_eq_right (by omega)]
        exact List.mem_singleton_self _
      · exact getD_lt (CutTree.groups_sorted (treeOf a) qs)
    down := fun l hl p hp ↦ by
      obtain ⟨j, j1, j2, j3, j4⟩ := local_digest hloc (show l < cutOf (dom a) from hl) hp
      exact ⟨j, j1, j2, j3, j4⟩ }

/-- **From the rows' list to all tokens.** -/
theorem tokens_listed (hp : Placed recCode k) (hmal : MallocSpec rt Sr) (hgr : GrowVecsSpec rt Sr) (hSr0 : Sr + (recFrame + 16) ≤ S) (hE : RecEntry rt S σ T pool wp' tb cell sc a W m0) (hI : RecImage S σ T pool wp' tb cell sc a m0)
    (htb : sc.tbs 0 = tb) (hC : OpenCx a m0 mQ own qp qc qs)
    (hdig : BytesAt mQ.dmem a.dataBufs.nodes ((cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).flatMap digestBytes))
    (h : ListAt rt S σ T pool wp' tb cell sc a m0 mQ own qs v2 σ1 lines gp rp vp wp lp sp tp bs gc rc wc st.data) (hpc : st.pc = Host.addrOf (k + 3977)) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : ∀ st' σ2 tp' tc' ts' ks', st'.pc = Host.addrOf (k + 4284) →
      PathAt rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 lines (restBs a qs lp wp vp rp gp wc rc gc own) (pathOf a qs sp lp wp (reg st.data .rbx)) st.data recFrame [] σ2 tp' tc' ts' ks' st'.data →
      ts'.map (·.2) = tokensOf a qs → reg st'.data .rbp = sp → reg st'.data .r15 = a.ps → reg st'.data .rbx = reg st.data .rbx → reg st'.data .rsi = fr m0 3136 → Reaches s0 st' → Eventually (step1 Host.exe) Z st') : Eventually (step1 Host.exe) Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  obtain ⟨d1, d2, -⟩ := dom_facts hE
  have hN1 := once_few qs
  have hfew := hC.few
  have hg2 := groups_few (a := a) (qs := qs)
  have hn := leaves_length (a := a) (qs := qs)
  have hcc := cut_cases a
  have hln : (leaves a qs).length ≤ 16000 := by
    rw [hn]
    rcases hcc with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
  let P := pathOf a qs sp lp wp (reg st.data .rbx)
  have hcx : LevelsCx (restBs a qs lp wp vp rp gp wc rc gc own) P st.data qs (nodeOf a qs) :=
    levels_cx hE hC hdig (h.since.same.sub fun b hb ↦ List.mem_cons_of_mem _ hb) h.groups.at' h.groups.size h.nodes
  have hown : news (8 * a.nLanes) bs (sortedOnce qs).length ++ (tp, 24 * (sortedOnce qs).length) :: (sp, 8 * qs.length) :: (localBs a qs lp ++ openBs qs wp vp rp gp wc rc gc) ++ own =
      [] ++ (tokBs (rowToks a qs bs) ++ (tp, 24 * (sortedOnce qs).length) :: (P.sp, P.cS) :: restBs a qs lp wp vp rp gp wc rc gc own) := by
    rw [news_toks _ bs _ (fun t ↦ rowBytes_len a ((sortedOnce qs).getD t 0))]
    simp only [List.nil_append, List.append_assoc, List.cons_append, restBs]
    rfl
  have hk := h.since.kept
  rw [hown] at hk
  let own' := [] ++ (tokBs (rowToks a qs bs) ++ (tp, 24 * (sortedOnce qs).length) :: (P.sp, P.cS) :: restBs a qs lp wp vp rp gp wc rc gc own)
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 (sortedOnce qs).length, BitVec.ofNat 64 (sortedOnce qs).length]
  have hA : Mid8At m0 [] p3977 (mg m0 st.data [] rs []) := rfl
  let E := p3977.envAt k (mg m0 st.data [] rs []) st.data
  have hwf : E.WFRo := wf8 H hAr hk hS hA extra_nil .nil
  have hm := mid_match8 (k := k) H hAr (Mid.start (L := []) (R := []) hk) hS hA (rgs := [(.rbp, .var 18), (.r8, .var 19), (.r10, .var 20)]) (us := [520, 3136, 3144, 48, 1640, 440]) (os := [1168]) (wds := []) rfl rfl (by decide) rfl
    (fun o ho ↦ by rw [List.mem_singleton.mp ho]; decide) rfl ⟨h.rbp, h.r8, h.r10, trivial⟩ trivial trivial trivial
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have f520 := gv h.size
  have f48 := gv h.groups.cut
  have f440 := gv h.n
  have f1640 := gv h.stay.nodes
  have f3136 := gv h.cap
  have f3144 : (NativeRustcX64.Sym.var (1000 + 3144)).eval E = tp := (gv h.ptr).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have p2 : 2 ^ dom a ≤ 2 ^ 28 := Nat.pow_le_pow_right (by decide) d2
  have hctz : (NativeRustcX64.Sym.un .ctz .W64 (.var (1000 + 520))).eval E = BitVec.ofNat 64 (dom a) := by
    show UnOp.apply .ctz .W64 ((NativeRustcX64.Sym.var (1000 + 520)).eval E) = _
    rw [f520]
    exact ProverAsm.Commit.X64.Keep.ctz_pow (by omega)
  have s1 := nv_add f520 f520
  have s2 := nv_shrc s1 (by omega) f48 (by omega)
  have s3 := nv_add f440 f440
  have s4 : (NativeRustcX64.Sym.bin .sub .W64 (.lit 18446744073709551608) (.var 18)).eval E = 0 - 8#64 - sp := by
    show BinOp.apply .sub .W64 (BitVec.ofNat 64 18446744073709551608) sp = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rfl
  refine Eventually.bind (p := fun st' ↦ st'.pc = Host.addrOf (k + 3978) ∧ Match E q3977.S0 st'.data ∧ Reaches s0 st')
    (walk_step hp q3977 hpc hwf hm ⟨trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ .done _ ⟨hl.2.2, hl.1, hr'⟩, trivial⟩) fun st1 ⟨hpc1, hm1, hr1⟩ ↦ ?_
  obtain ⟨d1', pc1⟩ := st1
  obtain rfl : pc1 = _ := hpc1
  refine (eventually_reaches (step_tz (placed_infix hp code3978) hwf hm1 (v := .var (1000 + 520)) tz_read)).bind fun st2 ⟨⟨hpc2, hm2⟩, hr2⟩ ↦ ?_
  refine (eventually_reaches (walk_then (R := fun st' ↦ ∃ lf ∈ _, Leaf.Holds E k lf st') hp q3979 hwf ⟨trivial, trivial, trivial⟩ hpc2 hm2 (allOf_of_forall fun lf hlf st' h ↦ .done _ ⟨lf, hlf, h⟩))).bind fun st3 ⟨⟨lf, hlf, hl⟩, hr3⟩ ↦ ?_
  have hr3 := (hr1.trans hr2).trans hr3
  have qz := nv_eq hctz (b := .lit 0) (y := 0) rfl (by omega) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact absurd (isT qz hl.2.1.1) (by omega)
  obtain ⟨hM, -⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(0, 24, 32), (0, 200, 208), (0, 448, 456), (0, 224, 232), (0, 880, 888), (0, 528, 544), (0, 1176, 1200)]) (L := pathL) (R := (a.ps, proverStateBytes) :: own') H hAr
    (Mid.start hk) hS hA extra_nil .nil (fun b hb ↦ List.mem_cons.mp hb) hl rfl (by omega) rfl rfl
    ⟨.inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, .inl ⟨rfl, by decide⟩, trivial⟩ rfl
  have f8 : ∀ {o x : Nat} {v : NativeRustcX64.Sym}, hasWord p3977 q3979.S1 0 (o + 8) v = true → v.eval E = BitVec.ofNat 64 x → x < 2 ^ 64 → FrWord m0 o x st3.data := fun {o x v} h1 h2 h3 ↦ by
    have := fr8 hA hl (o := o) (v := v) h1
    rwa [show NativeRustcX64.Sym.eval _ _ = _ from h2, toNat_of h3] at this
  have w : ∀ {o v : Nat}, FrWord m0 o v st.data → clear pathL o = true → o + 8 ≤ 7832 → FrWord m0 o v st3.data := fun h1 h2 h3 ↦ hM.frame.frWord h1 h2 h3
  have hfix : ∀ {o v : Nat}, FrWord m0 o v mQ → clear wroteO o = true → clear pathL o = true → o + 8 ≤ 7832 → FrWord m0 o v st3.data := fun h1 h2 h3 h4 ↦ w (h.since.frame.frWord h1 h2 h4) h3 h4
  have hrsp : rspOf mQ = rspOf m0 - BitVec.ofNat 64 recFrame := hC.fixed.rsp
  have w208 : FrWord m0 208 a.dataBufs.nodes.toNat mQ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpd, -⟩ := hE.pre
    obtain ⟨-, -, ⟨⟨_, -, hv8, -⟩, -⟩, -⟩ := hpd
    rw [off_off] at hv8
    have := hC.fixed.witness (208, 128) (by decide)
    rw [hrsp, show wordOf m0.dmem (off a.data (208, 128).2) 8 = a.dataBufs.nodes.toNat from usize_word hv8] at this
    exact this
  have w7824 : FrWord m0 7824 a.ps.toNat mQ := by
    have := hC.fixed.words (7824, a.ps.toNat) (by simp [recFixed])
    rw [hrsp] at this
    exact this
  have hnl : (cutNodes (dom a) (cutOf (dom a)) (committedWord a.μ a.ρ a.stack)).length < 2 ^ 64 := by
    have := word_lt st.data.dmem (fr m0 1640)
    rw [h.stay.nodes.2] at this
    exact this
  have hrl : (rowToks a qs bs).length = (sortedOnce qs).length := by simp [rowToks]
  have hget : ∀ t (ht : t < (rowToks a qs bs).length), (rowToks a qs bs)[t] = (bs t, (rowK a ((sortedOnce qs)[t]'(hrl ▸ ht))).flatMap K.toBytes) := fun t ht ↦ by
    simp only [rowToks, List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hrl ▸ ht)]
    rfl
  have hsame := hM.same
  have mem' : ∀ b ∈ own', b ∈ (a.ps, proverStateBytes) :: own' := fun b hb ↦ List.mem_cons_of_mem _ hb
  have hpath : PathAt rt S σ T pool wp' tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 lines (restBs a qs lp wp vp rp gp wc rc gc own) P st.data recFrame [] σ1 tp (sortedOnce qs).length (rowToks a qs bs) (sortedOnce qs) st3.data := by
    have toks0 : TokL st.data.dmem tp (rowToks a qs bs) := fun t ht ↦ by
      rw [hget t ht]
      exact h.toks t (hrl ▸ ht)
    have nums0 : Has (sortedOnce qs).length (fun i ↦ (sortedOnce qs).getD i 0) sp st.data := usizesAt_has h.list
    exact {
      kept := hM.kept
      frame := hM.frame
      same := hsame.sub fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ e ▸ List.mem_cons_self) fun hb ↦ mem' _ (by simp [own', hb])
      words := fun p hp' ↦ by
        simp only [PathN.words, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact w h.groups.cut rfl (Nat.le_of_ble_eq_true rfl)
        · exact w h.rbx rfl (Nat.le_of_ble_eq_true rfl)
        · exact w h.nodesLen rfl (Nat.le_of_ble_eq_true rfl)
        · exact w h.nodesPtr rfl (Nat.le_of_ble_eq_true rfl)
        · have := fr8 hA hl (o := 192) (v := .bin .sub .W64 (.lit 18446744073709551608) (.var 18)) rfl
          rwa [show NativeRustcX64.Sym.eval _ _ = _ from s4] at this
        · exact w h.groups.ptr rfl (Nat.le_of_ble_eq_true rfl)
        · exact hfix w208 rfl rfl (Nat.le_of_ble_eq_true rfl)
        · exact f8 (o := 216) (v := .var (1000 + 1640)) rfl f1640 hnl
        · exact w h.groups.len rfl (Nat.le_of_ble_eq_true rfl)
        · exact f8 (o := 440) (v := .bin .add .W64 (.var (1000 + 440)) (.var (1000 + 440))) rfl (s3.trans (by rw [← Nat.two_mul]; rfl)) (by show 2 * (leaves a qs).length < _; omega)
        · exact f8 (o := 520) (v := .bin .add .W64 (.var (1000 + 520)) (.var (1000 + 520))) rfl (s1.trans (by rw [← Nat.two_mul]; rfl)) (by show 2 * 2 ^ dom a < _; omega)
        · exact f8 (o := 528) (v := .un .ctz .W64 (.var (1000 + 520))) rfl hctz (by show dom a < _; omega)
        · refine f8 (o := 872) (v := .bin .shr .W64 (.bin .add .W64 (.var (1000 + 520)) (.var (1000 + 520))) (.var (1000 + 48))) rfl (s2.trans (by rw [← Nat.two_mul]; rfl)) ?_
          have : 2 * 2 ^ dom a / 2 ^ cutOf (dom a) ≤ 2 * 2 ^ dom a := Nat.div_le_self _ _
          show 2 * 2 ^ dom a / 2 ^ cutOf (dom a) < _
          omega
        · exact hfix w7824 rfl rfl (Nat.le_of_ble_eq_true rfl)
      toks := toks0.keep (fun i hi ↦ hsame (tp, 24 * (sortedOnce qs).length) (mem' _ (by simp [own'])) _ (inRange_lt' (by rw [← hrl]; exact hi))) fun x hx q hq ↦ hsame x (mem' _ (by simp [own', hx])) q hq
      cap := f8 (o := 1168) (v := .var (1000 + 3136)) rfl f3136 (by omega)
      ptr := by
        have := fr8 hA hl (o := 1176) (v := .var (1000 + 3144)) rfl
        rwa [show NativeRustcX64.Sym.eval _ _ = _ from f3144] at this
      len := hrl ▸ f8 (o := 1184) (v := .var 20) rfl rfl (by omega)
      le := Nat.le_of_eq hrl
      nums := nums0.same fun i hi ↦ hsame (sp, 8 * qs.length) (mem' _ (by simp [own', P, pathOf])) _ (inRange_lt (by show i < 8 * qs.length; omega))
      r14 := hM.r14 }
  have hmap : (rowToks a qs bs).map (·.2) = (sortedOnce qs).map fun q ↦ (rowK a q).flatMap K.toBytes := by
    refine List.ext_getElem (by simp [hrl]) fun i h1 h2 ↦ ?_
    rw [List.getElem_map, hget, List.getElem_map]
  have hlen0 := once_some hC.some
  refine levels_from H hAr hp hS hcx hSr0 hmal hgr stop (all := tokensOf a qs) cont (dom a - 1) 0 ((sortedOnce qs).map fun q ↦ (rowK a q).flatMap K.toBytes, sortedOnce qs) (by show _ = dom a; omega) ?_
    ⟨once_pairwise qs, fun x ↦ by simp [once_mem]⟩ (by simpa using hlen0) (by simp; omega) st3 σ1 tp (sortedOnce qs).length (rowToks a qs bs) hl.2.2
    ⟨hpath, f8 (o := 16) (v := .lit 0) rfl rfl (by decide), hmap, leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, (leaf_reg hl (v := .var (1000 + 48)) rfl).trans f48, (leaf_reg hl (v := .ptr 0 3144) rfl).trans (ptr8 hA 3136)⟩ hr3
  show ((List.range' 0 (dom a - 1 + 1)).foldl (openLevel (nodeOf a qs)) ((sortedOnce qs).map fun q ↦ (rowK a q).flatMap K.toBytes, sortedOnce qs)).1 = _
  rw [show dom a - 1 + 1 = dom a by omega]
  unfold tokensOf openTokens
  simp only [Nat.log2_two_pow, List.range_eq_range']
  rfl

end

end

#guard_axioms tokens_listed

end ProverAsm.Whir.Rec.OpenFirst
