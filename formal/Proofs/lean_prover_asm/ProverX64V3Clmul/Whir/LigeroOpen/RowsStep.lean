module

public import ProverX64V3Clmul.Whir.LigeroOpen.Entry
public import ProverX64V3Clmul.Whir.LigeroOpen.RowsPre
public import ProverAsm.Commit.X64.Rows.SelectedBody
import all ProverX64V3Clmul.Whir.LigeroOpen.EntryCuts
import ProverAsm.Commit.X64.Keep.PubExit
import ProverAsm.Whir.Rec.Kit.Step
import ProverAsm.Whir.Rec.OpenLater.Back
import ProverAsm.Whir.Rec.OpenFirst.FillModel
import ProverAsm.Model.Merkle.Complete.Groups
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: the call of `AdditiveNttF64::rows`

`after_rows`: from the entry to the return of `rows`, or the end for want of memory: the opened leaves' positions and rows are in two new blocks.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.LigeroWitnessOpen (code)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverX64V3Clmul.Whir.Open (Has GroupPositionsSpec OpenArgs OpenPre witnessBytes rowWords openTables)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverAsm.Contract.Whir (CallKept pushed)
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Commit.X64.Rows (RowsPostOff rowsOut getD_rowsOut length_rowsOut)
open ProverAsm.Model.Merkle
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The call's view, with the two blocks. -/
def callV (a : OpenArgs) (r pb : BitVec 64) (pc : Nat) (rb : BitVec 64) (rc : Nat) : Vw := ⟨a, r, pb, pc, rb, rc, (treeO a).groupPositions a.qs⟩

/-- **After `rows`**, at the state `st`: `m2` is its data with the registers of the callee's entry, whose RSP is the base `b` of the walk's frame. -/
structure AfterRows [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m : MachineData) (k : Nat) (σ2 : RtState) (lines2 : Nat → BitVec 64 × Nat)
    (m2 : MachineData) (pb : BitVec 64) (pc : Nat) (rb : BitVec 64) (rc : Nat) (st : MachineState) : Prop where
  kept : CallKept rt (S - 288) σ T pool wp (sc.tbs 0) cell sc 656 [] (kP S m) m σ2 lines2 [(rb, 8 * rc), (pb, 8 * pc)] m2
  dmem : st.data.dmem = m2.dmem
  df : st.data.df = false
  next : st.pc = Host.addrOf (k + 27)
  rsp : reg st.data .rsp = rspOf m - 656#64 + 8#64
  r15 : reg st.data .r15 = a.w
  r14 : reg st.data .r14 = BitVec.ofNat 64 a.qs.length
  r13 : reg st.data .r13 = a.q
  rbp : reg st.data .rbp = pb
  words : ∀ w ∈ [(80, (callV a (reg m .rdi) pb pc rb rc).ps.length), (160, cutOf a.N), (264, rc), (272, rb.toNat), (280, 48 * (callV a (reg m .rdi) pb pc rb rc).ps.length), (288, pc), (296, pb.toNat), (328, (reg m .rdi).toNat)],
    WordAt m2.dmem (rspOf m - 656#64 + BitVec.ofNat 64 w.1) 8 w.2
  blk : Blk [(callV a (reg m .rdi) pb pc rb rc).pos, (callV a (reg m .rdi) pb pc rb rc).rows] m2.dmem

end

public section

local notation "Ev" => Eventually (step1 Host.exe)

/-- The positions of the opened leaves. -/
theorem posO_facts {a : OpenArgs} (h0 : a.qs ≠ []) (hq : ∀ q ∈ a.qs, q < 2 ^ a.N) (few : a.qs.length * 2 ^ cutOf a.N < 2 ^ 38) :
    0 < ((treeO a).groupPositions a.qs).length ∧ ((treeO a).groupPositions a.qs).Pairwise (· < ·) ∧ (∀ q ∈ (treeO a).groupPositions a.qs, q < 2 ^ a.N) ∧ ((treeO a).groupPositions a.qs).length < 2 ^ 38 := by
  have hc : cutOf a.N ≤ a.N := by unfold cutOf; split <;> omega
  refine ⟨?_, CutTree.groupPositions_sorted _ _, fun q hx ↦ ?_, ?_⟩
  · obtain ⟨q, hx⟩ := List.exists_mem_of_ne_nil _ h0
    exact List.length_pos_of_mem ((CutTree.mem_groupPositions (treeO a) a.qs q).mpr ⟨q, hx, rfl⟩)
  · obtain ⟨p, hp, e⟩ := (CutTree.mem_groupPositions (treeO a) a.qs q).mp hx
    have e : q >>> cutOf a.N = p >>> cutOf a.N := e
    have hp := hq p hp
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow] at e
    have h1 : 2 ^ a.N = 2 ^ (a.N - cutOf a.N) * 2 ^ cutOf a.N := by rw [← Nat.pow_add, Nat.sub_add_cancel hc]
    rw [h1] at hp ⊢
    have h2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hp
    rw [← e] at h2
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp h2
  · rw [CutTree.length_groupPositions]
    have h1 : ((treeO a).groups a.qs).Nodup := (CutTree.groups_sorted (treeO a) a.qs).imp fun h ↦ Nat.ne_of_lt h
    have h2 : ∀ g ∈ (treeO a).groups a.qs, g ∈ a.qs.map (· >>> cutOf a.N) := fun g hg ↦ List.mem_map.mpr ((CutTree.mem_groups (treeO a) a.qs g).mp hg)
    have h3 : ((treeO a).groups a.qs).length ≤ a.qs.length := by simpa using (h1.subperm h2).length_le
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h3) few

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m : MachineData} {k kr S0 Sw Sg Sr : Nat}

/-- The walk's view of the entry, as far as the call of `rows`: it only reads. -/
theorem entry_fx (h : OpenPre rt S σ T pool wp cell sc a m) (hS : 944 ≤ S) :
    E0 (Fx.of rt σ m (S - 288) 656 ["malloc", "free", "memcpy"] [(a.w, 176), (a.q, 8 * a.qs.length)] []) a (reg m .rdi) := by
  have H := home h (by omega)
  have hst := h.rt.1
  have q0 : 0 < a.qs.length := List.length_pos_iff.mpr h.some
  have hw : (a.w, 176) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  have hq : (a.q, 8 * a.qs.length) ∈ a.regions m := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.tail _ (.head _))))
  have hp : Apart a.w 176 a.q (8 * a.qs.length) := by
    have h1 := h.apart.1.2
    unfold OpenArgs.regions at h1
    have h2 := (List.pairwise_append.mp (List.pairwise_append.mp h1).1).1
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp h2).2).1 (a.q, 8 * a.qs.length) (.head _)
  have hR : Regions σ m (S - 288) ([(a.w, 176), (a.q, 8 * a.qs.length)] ++ []) := by
    refine ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr hp⟩
    have hr : r ∈ a.regions m := by
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hw
      · exact hq
    obtain ⟨r1, r2, r3⟩ := h.apart.1.1 r hr
    exact ⟨OffStack.less hst (Nat.sub_le _ _) r1, r2, r3⟩
  have hm : ∀ r ∈ [(a.w, 176), (a.q, 8 * a.qs.length)] ++ [], Mapped m.dmem r.1 r.2 := fun r hr ↦ regions_mapped h r (by
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact hw
      · exact hq)
  have h63 : 2 ^ a.N ≤ 2 ^ 63 := by
    have h2 : 48 * 2 ^ a.N < 2 ^ 60 := h.fits
    omega
  exact
    { ok := Fx.of_ok H.rt h.rule (by omega) (by decide) (by decide) hR hm
      F := rfl, gv := rfl
      hp := Hp.start (x := Fx.of rt σ m (S - 288) 656 ["malloc", "free", "memcpy"] [(a.w, 176), (a.q, 8 * a.qs.length)] []) ⟨H.rt.2.1, H.rt.2.2.1, H.rt.2.2.2.2.1⟩ (fun _ h ↦ absurd h List.not_mem_nil) h.rule.2
      gots := fun l hl ↦ ⟨Fx.of_got H.rt hl ((by decide : ∀ l ∈ ["malloc", "free", "memcpy"], l ∈ runtimeSyms) l hl), fun i hi ↦ got_byte H.rt ((by decide : ∀ l ∈ ["malloc", "free", "memcpy"], l ∈ runtimeSyms) l hl) hi⟩
      w := ⟨(h.apart.1.1 _ hw).1.1, by decide, fun i hi ↦ .inr ⟨(a.w, 176), .head _, inRange_lt (a := a.w) hi⟩⟩
      q := fun q hq ↦ .inr ⟨(a.q, 8 * a.qs.length), .tail _ (.head _), hq⟩
      qr := h.queries
      qgot := (h.apart.1.1 _ hq).2.2
      some := q0
      rows := fun q hq ↦ Nat.lt_of_lt_of_le (h.rows q hq) h63
      few := Nat.lt_trans h.few (by decide)
      cut := by
        have := ProverAsm.Bus.X64.wordAt_of_usizeAt h.witness.tree.2.2.1
        unfold off at this
        rwa [shift_add] at this
      rdi := rfl, rsi := h.rsi, rdx := h.rdx, rcx := h.rcx }

/-- **From the entry to the return of `rows`**, or the end for want of memory. -/
theorem after_rows (h : OpenPre rt S σ T pool wp cell sc a m) (hp : Placed code k) (hl : ProverAsm.Contract.Prove.PlacedCode.ListPlaced) (hr : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr) (hR : RuntimeContracts rt S0 Sw (sc.tbs 0) cell sc.off)
    (hbc : BcmpSpecDf S0) (hcxa : CxaThreadAtexitLinked) (hgs : GroupPositionsSpec rt Sg) (hSg : Sg + 944 ≤ S) (hS0 : S0 + 3560 ≤ Sr) (hSw : S0 + 2192 ≤ Sw) (hSr : Sr + 944 ≤ S) :
    Ev (fun st ↦ (∃ σ2 lines2 m2 pb pc rb rc, AfterRows rt S σ T pool wp cell sc a m k σ2 lines2 m2 pb pc rb rc st) ∨ Runtime.MemoryAbort st) ⟨m, Host.addrOf k⟩ := by
  have H := home h (by omega)
  obtain ⟨x, hx⟩ : ∃ x, x = Fx.of rt σ m (S - 288) 656 ["malloc", "free", "memcpy"] [(a.w, 176), (a.q, 8 * a.qs.length)] [] := ⟨_, rfl⟩
  have e : E0 x a (reg m .rdi) := hx ▸ entry_fx h (by omega)
  have x1 : x.rt = rt := by rw [hx]; rfl
  have x2 : x.σ0 = σ := by rw [hx]; rfl
  have x3 : x.m0 = m := by rw [hx]; rfl
  have x4 : x.S = S - 288 := by rw [hx]; rfl
  have x5 : ∀ q, ¬ x.Wr q := fun q hq ↦ by rw [hx] at hq; obtain ⟨_, hr, -⟩ := hq; exact absurd hr List.not_mem_nil
  obtain ⟨g0, h0⟩ := enter (k := k) e
  rw [x3] at h0
  refine (to_rows e hp (x1 ▸ hgs) (by rw [x4]; omega) h0).bind fun st h26 ↦ ?_
  rcases h26 with ⟨pb, pc, g, h26⟩ | h26
  swap
  · exact .done _ (.inr (.inl h26))
  have f := h26.p
  refine h26.at2.walk hp w26 (by exact ⟨rfl, trivial⟩) ⟨fun st1 hl1 ↦ ?_, trivial⟩
  obtain ⟨hp1, hs1⟩ := h26.leaf e.ok hl1.1 (lim := []) (by rw [e.F]; decide +kernel) fun _ h ↦ absurd h List.not_mem_nil
  obtain ⟨⟨σ1, hh⟩, hdf⟩ := hp1
  have hsp := h26.rsp hl1.1 r26.1
  rw [x3, e.F] at hsp
  have hb0 : (c26.regions g)[0]? = some (g 17, 664) := rfl
  have hg : g 17 = rspOf st1.data := by rw [base_eq h26.at2.fixed, x3, e.F, hsp]
  have wk : ∀ {o : Nat} {y : Sym}, (⟨0, o, 8, y⟩ : Write) ∈ c26.words → o + 8 ≤ 664 → WordAt st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 o) 8 (y.eval (c26.envAt k g st.data)).toNat := fun {o y} hw ho ↦ by
    have h1 := List.all_eq_true.mp k26 _ hw
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Option.isNone_iff_eq_none] at h1
    rw [← hg]
    exact h26.known hl1.1 hw rfl hb0 ho h1.2
  have hfx : ∀ r : Reg64, g r.idx = reg m r := fun r ↦ by rw [h26.at2.fixed.regs r, x3]
  have hpb : (pb, 8 * pc) ∈ blks [(posV a (reg m .rdi) pb pc).pos] := List.mem_singleton_self _
  -- What the kit keeps.
  have hk : CallKept rt (S - 288) σ T pool wp (sc.tbs 0) cell sc 656 [] (kP S m) m σ1 sc.lines [(pb, 8 * pc)] st1.data := by
    have hh' : Heap rt σ m x.St [] [(pb, 8 * pc)] [] σ1 st1.data := by have := hh; rwa [x1, x2, x3, e.gv] at this
    refine kept_of H hh' (fun q hq ↦ hq.elim (fun hq ↦ by rwa [x3, x4] at hq) fun hq ↦ absurd hq (x5 q)) (fun q hq ↦ ?_) hsp hdf (fun r hr ↦ ?_) ?_
    · have := h26.outside e.ok hl1.1 (lim := []) (by rw [e.F]; decide +kernel) (fun _ h ↦ absurd h List.not_mem_nil) q
      rw [x2, x3, x4, e.gv] at this
      refine this fun hx ↦ hq ?_
      rcases hx with hx | hx | hx | hx | ⟨_, hx, -⟩
      · exact .inl hx
      · exact .inr (.inl hx)
      · exact absurd hx (x5 q)
      · exact .inr (.inr hx)
      · exact absurd hx List.not_mem_nil
    · have ad : ∀ {n o : Nat}, n + o = 656 → rspOf m - BitVec.ofNat 64 n = rspOf st1.data + BitVec.ofNat 64 o := fun {n o} hn ↦ by
        rw [hsp, ← hn, BitVec.ofNat_add]; generalize BitVec.ofNat 64 n = y; generalize BitVec.ofNat 64 o = z; bv_omega
      have go : ∀ {n o : Nat} {r : Reg64}, n + o = 656 → (⟨0, o, 8, .var r.idx⟩ : Write) ∈ c26.words → WordAt st1.data.dmem (rspOf m - BitVec.ofNat 64 n) 8 (reg m r).toNat := fun {n o r} hn hw ↦ by
        rw [ad hn, ← hfx r]; exact wk hw (by omega)
      unfold pushed at hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
      · exact go (n := 48) (o := 608) (r := .rbx) (by decide) (by decide +kernel)
      · exact go (n := 40) (o := 616) (r := .r12) (by decide) (by decide +kernel)
      · exact go (n := 32) (o := 624) (r := .r13) (by decide) (by decide +kernel)
      · exact go (n := 24) (o := 632) (r := .r14) (by decide) (by decide +kernel)
      · exact go (n := 16) (o := 640) (r := .r15) (by decide) (by decide +kernel)
      · exact go (n := 8) (o := 648) (r := .rbp) (by decide) (by decide +kernel)
    · refine ProverAsm.Commit.X64.Keep.retOf_same (m := m) (m' := { st1.data with regs := m.regs }) rfl ?_
      have h1 := wk (o := 656) (y := .var 16) (by decide +kernel) (by decide)
      have h2 : (Sym.var 16).eval (c26.envAt k g st.data) = word m.dmem (rspOf m) := by rw [← x3]; exact h26.at2.fixed.ret
      rw [h2, hsp, BitVec.sub_add_cancel] at h1
      exact word_at h1
  -- The callee's precondition.
  have hps : (posV a (reg m .rdi) pb pc).ps = (treeO a).groupPositions a.qs := rfl
  obtain ⟨p0, p1, p2, p3⟩ := posO_facts h.some h.rows h.few
  have hb1 : Blk [(posV a (reg m .rdi) pb pc).pos] st1.data.dmem := f.blk.keep hs1 (fun _ ho ↦ mem_blks ho) fun _ _ _ _ hW ↦ noW hW
  obtain ⟨hle, hhas⟩ := hb1.all _ (List.mem_singleton_self _)
  have hlive := hk.la.2.2 _ (hk.own.live _ (List.mem_singleton_self _))
  have hle' : ((treeO a).groupPositions a.qs).length ≤ pc := by have : 8 * ((treeO a).groupPositions a.qs).length ≤ 8 * pc := hle; omega
  have hus : ProverAsm.Statement.Whir.UsizesAt st1.data.dmem pb ((treeO a).groupPositions a.qs) := by
    have hhas : Has ((treeO a).groupPositions a.qs).length (posV a (reg m .rdi) pb pc).p pb st1.data := hhas
    have := hhas.usizes (fun i hi ↦ hlive.1 i (by show i < 8 * pc; omega)) (by have := hlive.2.1; unfold NoWrap at this ⊢; simp only at this; omega)
    rwa [show (List.range ((treeO a).groupPositions a.qs).length).map (posV a (reg m .rdi) pb pc).p = (treeO a).groupPositions a.qs from
      List.ext_getElem (by simp) fun i h1 h2 ↦ by rw [List.getElem_map, List.getElem_range]; exact List.getD_eq_getElem _ _ h2] at this
  have nv : ∀ {o n : Nat} {j : Nat}, (⟨0, o, 8, .var j⟩ : Write) ∈ c26.words → o + 8 ≤ 664 → g j = BitVec.ofNat 64 n → n < 2 ^ 64 → WordAt st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 o) 8 n := fun {o n j} hw ho hj hn ↦ by
    have h1 := wk hw ho
    rwa [show (Sym.var j).eval (c26.envAt k g st.data) = g j from rfl, hj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at h1
  have rv : ∀ {r : Reg64} {y : Sym}, w26.S0.reg r = some y → reg st1.data r = y.eval (c26.envAt k g st.data) := fun hr ↦ hl1.1.regs _ _ hr
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11⟩ := r26
  have E : AtRows rt S Sr σ σ1 T pool wp cell sc a m st1.data pb pc ((treeO a).groupPositions a.qs) :=
    { h := h, hS := by omega, hcxa := hcxa, hk := hk, hSr := by omega, p0 := p0, p1 := p1.imp Nat.le_of_lt, p2 := p2, few := by omega, hpc := hle', al := f.al, hus := hus
      harg := nv (o := 8) (j := 24) (by decide +kernel) (by decide) f.g24 (by show ((treeO a).groupPositions a.qs).length < 2 ^ 64; omega)
      hdi := by rw [rv r2, ← hg]; exact eval_ptr (env := c26.envAt k g st.data) hb0 264
      hsi := by rw [rv r3]; show g 4 + _ = _; rw [f.g4]; rfl
      hdx := (rv r4).trans f.g4
      hcx := rv r5, hr8 := rv r6, hr9 := (rv r7).trans f.g22 }
  have hst1 : st1 = ⟨st1.data, Kraken.label! rowsLabel⟩ := by rw [← show st1.pc = Kraken.label! rowsLabel from hl1.2.2.1]
  rw [hst1]
  refine (Deployment.C4.Target.selected_kept_off hl hr hR hbc hS0 hSw E.pre E.more E.tag).mono fun st2 h2 ↦ ?_
  rcases h2 with ⟨t1, t2, σ2, lines2, rb, rc, ⟨hD, hSv, hdf2, hso⟩, hv, hcap, hfr, hoff⟩ | h2
  swap
  · exact .inr h2
  refine .inl ⟨σ2, lines2, { st2.data with regs := st2.data.regs.set64 .rsp (rspOf st1.data) }, pb, pc, rb, rc, ?_⟩
  rw [E.hdi] at hso hv hcap
  have fr := fun {o n q} ↦ E.fb (o := o) (n := n) (q := q)
  have src : ∀ q, InRange rb (8 * rc) q → RtMem σ1 T sc.lines st1.data.dmem q := fun q hq ↦ by
    have := (hfr.1.2.2 _ hq).1
    rw [eq_add_off] at this
    rcases this with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact hx
  have hso : SameOutside st1.data.dmem st2.data.dmem fun q ↦ DispatchMem Sr σ1 pool wp T { sc with lines := sc.lines } st1.data q ∨ InRange (rspOf st1.data + BitVec.ofNat 64 264) 24 q := fun q hq ↦ hso q fun hx ↦ hq (by
    rcases hx with ⟨hx, -⟩ | hx | hx
    · exact .inl hx
    · exact .inr hx
    · exact .inl (rtMem_disp (src q hx)))
  have hnew : (rb, 8 * rc) ∉ [(pb, 8 * pc)] := fun hb ↦ by
    rcases hfr.2.2 with hx | ⟨i, hi, hx⟩
    · exact hx (hk.own.live _ hb)
    · exact hk.offLines _ hb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hx.symm⟩)
  have h48 : 48 ≤ S - 288 := by omega
  have hk2 : CallKept rt (S - 288) σ T pool wp (sc.tbs 0) cell sc 656 [] (kP S m) m σ2 lines2 [(rb, 8 * rc), (pb, 8 * pc)] { st2.data with regs := st2.data.regs.set64 .rsp (rspOf st1.data) } := by
    refine hk.dispatch (f' := 656) (old := []) (W := InRange (rspOf st1.data + BitVec.ofNat 64 264) 24) H (by decide) (by omega) hD (fun q hq hm ↦ hSv.2 q (fun hx ↦ hq (.inl hx)) hm) (fun _ hb ↦ absurd hb List.not_mem_nil) hso
      (fun q hq ↦ (fr (o := 264) (n := 24) (by decide) (by decide) hq).1) ?_ hdf2 (fun b hb ↦ ?_) (List.nodup_cons.mpr ⟨hnew, List.nodup_singleton _⟩)
    · show (st2.data.regs.set64 .rsp _).get64 .rsp = _
      rw [get64_set64_self, hsp]
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine .inr ⟨hfr.2.1, fun q hq ↦ .inl (src q hq), fun hx ↦ ?_⟩
        obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
        exact hoff i (List.mem_range.mp hi) he.symm
      · exact .inl ⟨hb, List.not_mem_nil⟩
  -- The bytes that `rows` leaves.
  have hrm := E.rsp
  have hr0 := H.rsp
  have fa := fun {o} ↦ E.addr (o := o)
  have same : ∀ {q}, Mine (S - 288) (kP S m) [(pb, 8 * pc)] m q → ¬ scratch st1.data Sr q → ¬ InRange (rspOf st1.data + BitVec.ofNat 64 264) 24 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun h1 h2 h3 ↦
    hso _ fun hx ↦ hx.elim (ProverAsm.Whir.Rec.OpenLater.mine_disp H hk h48 h1 h2) h3
  have noscr : ∀ {q}, ¬ scratchRet st1.data Sr q → ¬ scratch st1.data Sr q := fun hn hx ↦ hn (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  have wkeep : ∀ {o n : Nat}, 8 ≤ o → o + 8 + 48 ≤ 656 → (o + 8 ≤ 264 ∨ 288 ≤ o) → WordAt st1.data.dmem (rspOf st1.data + BitVec.ofNat 64 o) 8 n → WordAt st2.data.dmem (rspOf st1.data + BitVec.ofNat 64 o) 8 n := fun {o n} h1 h2 h3 hw ↦
    hw.of_agree fun i hi ↦ by
      have hq := fr (o := o) (n := 8) h1 h2 (inRange_lt' hi)
      refine same hq.1 (noscr hq.2.1) fun hx ↦ ?_
      rw [inRange_iff (by have := E.fw (o := 264) (n := 24) (by decide); exact this), fa (by decide), BitVec.add_assoc, ← BitVec.ofNat_add, fa (by omega)] at hx
      omega
  have uw : ∀ {o n : Nat}, UsizeAt st2.data.dmem (off (rspOf st1.data + BitVec.ofNat 64 264) o) n → WordAt st2.data.dmem (rspOf st1.data + BitVec.ofNat 64 (264 + o)) 8 n := fun {o n} hu ↦ by
    have := ProverAsm.Bus.X64.wordAt_of_usizeAt hu
    unfold off at this
    rwa [shift_add] at this
  have hbase : rspOf m - 656#64 = rspOf st1.data := hsp.symm
  have hlen : (rowsOut a.N a.start rowWords a.lane ((treeO a).groupPositions a.qs)).length = 48 * ((treeO a).groupPositions a.qs).length := length_rowsOut _
  obtain ⟨⟨cap, v0, v8, v16, vle, -⟩, hks⟩ := hv
  have hcc : cap = rc := by exact (ProverAsm.Bus.X64.wordAt_of_usizeAt v0).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt hcap).2
  subst hcc
  rw [hlen] at v16 vle
  have cs : ∀ {r : Reg64}, calleeSaved r = true → reg st2.data r = reg st1.data r := fun hr ↦ hSv.1 _ hr
  have hn64 : ((treeO a).groupPositions a.qs).length < 2 ^ 38 := p3
  exact
    { kept := hk2, dmem := rfl, df := hdf2, next := t1.trans hl1.2.2.2
      rsp := by rw [hbase]; exact t2
      r15 := (cs rfl).trans ((rv r8).trans f.g4), r14 := (cs rfl).trans ((rv r9).trans f.g2), r13 := (cs rfl).trans ((rv r10).trans f.g3), rbp := (cs rfl).trans ((rv r11).trans f.g22)
      words := fun w hw ↦ by
        rw [hbase]
        show WordAt st2.data.dmem _ 8 _
        have hpcl : pc < 2 ^ 64 := by have := hlive.2.2.2.1; simp only at this; omega
        have hc64 : cutOf a.N < 2 ^ 64 := by unfold cutOf; split <;> decide
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact wkeep (o := 80) (by decide) (by decide) (by decide) (nv (o := 80) (j := 24) (by decide +kernel) (by decide) f.g24 (by show ((treeO a).groupPositions a.qs).length < 2 ^ 64; omega))
        · exact wkeep (o := 160) (by decide) (by decide) (by decide) (nv (o := 160) (j := 28) (by decide +kernel) (by decide) f.g28 hc64)
        · exact uw (o := 0) (by unfold off; rw [BitVec.add_zero]; exact v0)
        · exact uw (o := 8) v8
        · exact uw (o := 16) v16
        · exact wkeep (o := 288) (by decide) (by decide) (by decide) (nv (o := 288) (j := 23) (by decide +kernel) (by decide) f.g23 hpcl)
        · exact wkeep (o := 296) (by decide) (by decide) (by decide) (nv (o := 296) (j := 22) (by decide +kernel) (by decide) (f.g22.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)) pb.isLt)
        · exact wkeep (o := 328) (by decide) (by decide) (by decide) (nv (o := 328) (j := 5) (by decide +kernel) (by decide) (f.g5.trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl)) (reg m .rdi).isLt)
      blk := by
        refine ⟨List.nodup_cons.mpr ⟨fun hx ↦ hnew (List.mem_singleton.mpr (List.mem_singleton.mp hx).symm), List.nodup_singleton _⟩, fun o ho ↦ ?_⟩
        show o.P st2.data.dmem
        rcases List.mem_cons.mp ho with rfl | ho
        · refine Obj.stay (callV a (reg m .rdi) pb pc rb cap).pos st1.data.dmem _ (fun q hq ↦ ?_) ⟨hle, hhas⟩
          have hq : InRange pb (8 * pc) q := hq
          have ns := hk.own_stk H (List.mem_singleton_self _) hq
          refine same (.inr (.inr ⟨_, List.mem_singleton_self _, hq⟩)) (fun hx ↦ ns (stk_ret H (hk.callee_ret H (by decide) (by omega) (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))))) fun hx ↦ ns (fr (o := 264) (n := 24) (by decide) (by decide) hx).2.2
        · obtain rfl := List.mem_singleton.mp ho
          refine ⟨Nat.mul_le_mul_left 8 vle, fun j hj ↦ ?_⟩
          have hj : j < 48 * ((treeO a).groupPositions a.qs).length := hj
          have h1 := ProverAsm.Whir.Rec.OpenFirst.ks_has (d := st2.data) hks j (by rw [hlen]; exact hj)
          refine h1.trans ?_
          have hd : j / 48 < ((treeO a).groupPositions a.qs).length := by omega
          have h2 := getD_rowsOut (N := a.N) (start := a.start) (n := rowWords) (lane := a.lane) (l := j % 48) (by show _ < 48; omega) ((treeO a).groupPositions a.qs) (j / 48) hd
          rw [show j / 48 * rowWords + j % 48 = j by show j / 48 * 48 + j % 48 = j; omega] at h2
          show ((rowsOut a.N a.start rowWords a.lane ((treeO a).groupPositions a.qs)).getD j 0).lane.toNat = ((a.word (((treeO a).groupPositions a.qs).getD (j / 48) 0)).getD (j % 48) 0).lane.toNat
          have key : ∀ (f : Nat → K) (l : Nat), l < 48 → ((List.range 48).map f).getD l 0 = f l := fun f l hl ↦ by rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hl]; rfl
          rw [h2, h.leaf _ (by rw [List.getD_eq_getElem _ _ hd]; exact p2 _ (List.getElem_mem _))]
          exact (congrArg (fun z : K ↦ z.lane.toNat) (key _ _ (Nat.mod_lt _ (by decide)))).symm }

end

end

#guard_axioms after_rows

end ProverX64V3Clmul.Whir.LigeroOpen
