module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.LastRow
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.FirstModel
public import ProverX64V3Clmul.KeccakGkr.Prove.Copy
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextSums
public import ProverX64V3Clmul.KeccakGkr.OpenFn.RunCalls2
public meta import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextHead
import ProverAsm.Heavy

/-!
# From the steps' sums to the first rows' buffer (x86-64)

The code moves the instance's vectors, makes the equality table of the packs, and asks for the point's buffer and for the rows' (directives `737` to `821`).

- `FWL`: words of the frame, as a list;
- `FirstMid`: the state at `821`, before the workers' slots are allocated;
- `SumsCut.toMid`: to that state, or to a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Mle.FillTab (Area stackFor)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt vecBlock pairBlock wordAt_of_natAt eAt_of_f192At)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get decNat nat64)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **Words of the frame**, by the code's offsets. -/
def FWL (c : OCall) (m : MachineData) (l : List (Nat × Nat)) : Prop := ∀ p ∈ l, FW c m p.1 p.2

/-- The words at the steps' sums. -/
def midW0 [Kraken.Labels] (c : OCall) (inP suP : BitVec 64) : List (Nat × Nat) :=
  [(360, c.ps.toNat), (792, c.out.toNat), (656, 4096), (664, inP.toNat), (784, 384307168202282325), (48, c.X.it.toNat), (112, c.col.size), (464, c.colP.toNat), (544, c.n), (608, 12), (672, 4096), (8, c.nv), (712, c.n), (720, suP.toNat), (728, c.n)]
/-- The instance's vectors, moved. -/
def midW1 (c : OCall) : List (Nat × Nat) :=
  [(40, c.mv.cb.1.toNat), (136, c.mv.cb.2), (128, c.mv.bb.1.toNat), (488, c.mv.bb.2), (576, c.mv.sb.2), (584, c.mv.sb.1.toNat), (592, c.n)]
/-- The packs' table. -/
def midW2 (c : OCall) (pkP : BitVec 64) : List (Nat × Nat) := [(680, 2 ^ c.P), (688, pkP.toNat), (696, 2 ^ c.P)]
/-- The point's vector; the closure's captures: the claim, the packs' table, `eq`, the inputs' sums, `γ`, the instance's sums. -/
def midW3 (c : OCall) (ptP : BitVec 64) : List (Nat × Nat) :=
  [(328, c.nv), (336, ptP.toNat), (344, 0), (256, c.ca.toNat), (264, (c.of 680).toNat), (272, c.ea.toNat), (280, (c.of 712).toNat), (288, (c.of 736).toNat), (296, (c.of 576).toNat)]
/-- The rows and the job's view. -/
def midW4 (c : OCall) (rwP : BitVec 64) : List (Nat × Nat) :=
  [(16, rwP.toNat), (88, rwP.toNat), (96, 1024), (104, c.n), (400, (c.of 424).toNat), (408, (c.of 88).toNat), (424, (c.of 256).toNat), (512, (c.of 400).toNat)]
def midW [Kraken.Labels] (c : OCall) (P : StepPtrs) : List (Nat × Nat) := midW0 c P.inP P.suP ++ midW1 c ++ midW2 c P.pkP ++ midW3 c P.ptP ++ midW4 c P.rwP

/-- **The rows' buffer is there** (directive 821). R12 and R15 have the lengths of the instance's tables of weights, RBP the steps' variables. -/
structure FirstMid [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (gamma : E) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body c lines (P.blocks c c.n) sp pf pv σc m
  r12 : reg m .r12 = 4096#64
  r15 : reg m .r15 = 4096#64
  rbp : reg m .rbp = BitVec.ofNat 64 c.nv
  words : FWL c m (midW c P)
  gammaAt : EsAt m.dmem (c.of 736) [gamma]
  nz : P.rwP ≠ 0
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  sumsAt : EsAt m.dmem P.suP c.inSums.toList
  packAt : EsF m.dmem P.pkP (2 ^ c.P) fun i ↦ c.pack.getD i 0
  held : HeldAs c c.mv.taken m
  drive : drive Script.sampleE c.sp c.pf = some (gamma, sp, pf)

/-- The start of a walk to the C library's function `f`. -/
def freeS' (f : Label) (rs : List Nat) (al : List (Sym × Nat × Int)) : SState :=
  vS (8 :: rs) ((List.range (rs.length + 1)).map (· + 1)) [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label f⟩] [] ((.label (f ++ "@GOTPCREL"), 1, 0) :: al)

/-! ## The walks' ends -/

abbrev pkS : Sym := .bin .add .W64 (.lit 18446744073709551612) (.reg .r14)
abbrev pgC : SBool := .and (.not (.cmp .ult .W64 pkS (.load 2 16 8))) (.not (.cmp .eq .W64 pkS (.load 2 16 8)))
def toH1R : To where
  stop := .at 760
  conds := [(pgC, false)]
  regs := [(.rbx, .ptr 0 696), (.rdx, pkS), (.rsi, .load 2 8 8), (.rdi, .ptr 0 696), (.r12, .load 1 64 8), (.r15, .load 1 40 8), (.r13, .reg .r13)]
  words := [(0, 144, .load 1 56 8), (0, 504, .load 1 48 8), (0, 56, .load 1 32 8), (0, 152, .load 1 24 8), (0, 600, .load 1 8 8), (0, 592, .load 1 0 8), (0, 608, .load 1 16 8)]
  fr := [(56, 64), (144, 160), (504, 512), (592, 616)]
def toH2R : To where
  stop := .call Field.MultilinearEqTable.entryLabel 761
  rsp := 8
  regs := same [.rdi, .rsi, .rdx, .rbx, .r12, .r13, .r15]
abbrev nvC : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 0 24 8) (.load 0 24 8)) (.lit 0)
abbrev ptB : Sym := .un .trunc .W32 (.bin .mul .W64 (.load 0 24 8) (.lit 8))
def toH3 : To where
  stop := .call "malloc" 768
  rsp := 8
  regs := [(.rdi, .bin .add .W64 ptB (.bin .mul .W64 ptB (.lit 2))), (.rbp, .load 0 24 8)] ++ same [.rbx, .r12, .r13, .r15]
abbrev rwC : SBool := .or (.cmp .ult .W64 (.reg .rbp) (.lit 56)) (.cmp .eq .W64 (.reg .rbp) (.lit 56))
def toHdR (i : Nat) (b : SBool) (v : Bool) : To where
  stop := .at i
  conds := [(b, v)]
  fr := [(0, 840)]
def toH4 : To where
  stop := .call "malloc" 802
  rsp := 8
  regs := [(.rdi, .bin .shl .W64 (.lit 96) (.reg .rbp)), (.rbx, .bin .shl .W64 (.lit 96) (.reg .rbp))] ++ same [.rbp, .r12, .r13, .r15]
  words := [(0, 312, .ptr 0 592), (0, 304, .ptr 0 752), (0, 296, .ptr 0 728), (0, 288, .reg .r13), (0, 280, .reg .rbx), (0, 272, .load 2 0 8), (0, 360, .lit 0), (0, 352, .reg .rax), (0, 344, .reg .rbp)]
  fr := [(272, 320), (344, 368)]
def toHn : To where
  stop := .call hErrL 798
  rsp := 8
  conds := [(raxC, true)]
  fr := [(0, 840)]
def toH5 : To where
  stop := .at 821
  regs := same [.rbp, .r12, .r15]
  words := [(0, 528, .ptr 0 416), (0, 424, .ptr 0 104), (0, 416, .ptr 0 440), (0, 120, .load 0 560 8), (0, 112, .lit 1024), (0, 104, .reg .rax), (0, 32, .reg .rax), (0, 440, .ptr 0 272)]
  fr := [(32, 40), (104, 128), (416, 432), (440, 448), (512, 536)]

end

public section

theorem h1Run : ∃ lv, run code jumpTargets [760, 3240] 737 (withB [frAl] (withV [] (vS [72, 24] [1, 2] [(.rsp, .ptr 0 16), (.rbp, .ptr 1 0), (.rbx, .ptr 2 0)] [] [] []))) = some lv ∧ lv.all (fun lf ↦ deadLf [(pgC, true)] lf || [toH1R].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem h2Run : ∃ lv, run code jumpTargets [] 760 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toH2R].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem h3Run : ∃ lv, run code jumpTargets [774] 761 (freeS' "malloc" [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toHdR 774 nvC true, toH3].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem h4Run : ∃ lv, run code jumpTargets [770, 794] 768 (freeS' "malloc" [8] [(.ptr 0 896, 2, 0)]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toH4, toHdR 794 rwC false, toHdR 770 (.not raxC) false].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem h5Run : ∃ lv, run code jumpTargets [821] 802 (vS [] [] [(.rsp, .ptr 0 16)] [] [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toHn, toH5].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem ptNull : ∃ lv, run code jumpTargets [794] 768 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 773 8].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem rwNull : ∃ lv, run code jumpTargets [821] 802 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 798 8].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem first_calls : (760, some Field.MultilinearEqTable.entryLabel) ∈ callsIn openCode 0 openCode.length ∧ (767, some "malloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length ∧ (801, some "malloc@GOTPCREL") ∈ callsIn openCode 0 openCode.length := by decide +kernel

/-- **A slice of elements** of the call. -/
theorem slice_at {R : BitVec 64 → Prop} {d : DataMem} {p : BitVec 64} {xs : List E} (h : ProverAsm.Statement.SliceAt 24 8 (ProverAsm.Statement.F192At R) d p.toNat xs) :
    NoWrap p (24 * xs.length) ∧ ∀ i < xs.length, EAt d (p + BitVec.ofNat 64 (24 * i)) (xs.getD i 0) := by
  obtain ⟨-, -, h1, h2⟩ := h
  refine ⟨h1, fun i hi ↦ ?_⟩
  have := eAt_of_f192At (h2 i hi)
  rwa [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, show xs[i] = xs.getD i 0 by simp [List.getD, List.getElem?_eq_getElem hi]] at this

theorem eAt_agree {d d' : DataMem} {a : BitVec 64} {x : E} (h : EAt d a x) (e : ∀ t < 24, d'.get? (a + BitVec.ofNat 64 t) = d.get? (a + BitVec.ofNat 64 t)) : EAt d' a x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.of_agree fun i hi ↦ e i (by omega), h2.of_agree fun i hi ↦ ?_, h3.of_agree fun i hi ↦ ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact e _ (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, Prove.add_add_ofNat]; exact e _ (by omega)

theorem perm5 {α : Type} [DecidableEq α] (a b c d e : α) (l : List α) : (a :: b :: c :: d :: e :: l).Perm (d :: e :: c :: b :: a :: l) :=
  List.perm_iff_count.mpr fun x ↦ by simp only [List.count_cons]; omega

/-! ## Lists of words -/

section
variable {c : OCall} {m m' : MachineData} {l l' : List (Nat × Nat)} {bl : List Region} {dr : List (Nat × Nat)}

theorem FWL.keep (h : FWL c m l) (Y : Stay c bl dr m.dmem m'.dmem) (ho : ((l.map (·.1)).all fun o ↦ okF dr o 8) = true) : FWL c m' l := fun p hp ↦ Y.fw (List.all_eq_true.mp ho p.1 (List.mem_map_of_mem hp)) (h p hp)

theorem FWL.append (h : FWL c m l) (h' : FWL c m l') : FWL c m (l ++ l') := fun p hp ↦ (List.mem_append.mp hp).elim (h p) (h' p)

/-- The word at place `i`. -/
theorem FWL.nth (h : FWL c m l) (i : Nat) {o v : Nat} (e : l[i]? = some (o, v)) : FW c m o v :=
  h (o, v) (List.mem_of_getElem? e)

theorem FWL.nil : FWL c m [] := fun _ h ↦ absurd h List.not_mem_nil

theorem FWL.cons {o v : Nat} (h : FW c m o v) (h' : FWL c m l) : FWL c m ((o, v) :: l) := fun p hp ↦ (List.mem_cons.mp hp).elim (fun e ↦ e ▸ h) (h' p)

end

section
variable [Host] {k S Sc : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {A : MachineState → Prop} {inP suP : BitVec 64} {gamma : E} {d : DataMem}

omit [Host] in
/-- The steps' variables are few: the column is in memory. -/
theorem nv_small [Kraken.Labels] (he : OEntry c) : c.nv < 56 := by
  obtain ⟨-, -, h1, -⟩ := he.colAt
  have hl : c.col.toList.length = 64 * 2 ^ c.nv := by rw [Array.length_toList]; exact he.facts.column
  rw [hl] at h1
  by_contra hn
  have h2 : 2 ^ 56 ≤ 2 ^ c.nv := Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- **From the steps' sums to the rows' buffer.** -/
theorem SumsCut.toMid (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (heq : EqTableAbort c.rt Sc c.X) (hSc : 160 ≤ Sc) (hS : Fits c (frameSize + stackFor c.P Sc)) (H : SumsCut c lines inP suP gamma sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 737)) (h0 : Reaches s st)
    (cont : ∀ st' σ' lines' P, P.inP = inP → P.ptP.toNat % 8 = 0 → FirstMid c lines' P gamma sp pf pv σ' st'.data → st'.pc = Host.addrOf (k + 821) → Reaches s st' → Eventually (step1 Host.exe) (OutL k s A) st') : Eventually (step1 Host.exe) (OutL k s A) st := by
  have hnv := nv_small he
  have hP5 := he.facts.steps
  have hP : c.P + 4 = c.nv := rfl
  have A0 := H.body.atL hpc
  have R0 := A0.run
  -- What the call gave.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, v0, -, -, v1, v2, v3, v4, v5, v6, v7, v8, v9, -⟩ := he.pre
  obtain ⟨p0, p1, p2, -⟩ := he.claimAt
  obtain ⟨_, ptq, _, ptw, ptl, ptc, _, pts⟩ := p0
  obtain ⟨_, _, _, _, suL, suE, _⟩ := v1
  obtain ⟨_, _, _, _, cwL, _⟩ := v4
  obtain ⟨_, _, _, _, bwL, _⟩ := v7
  have hia : ∀ q, InRange c.ia 72 q → ClB c q := fun q hq ↦ ⟨(c.ia, 72), by simp, hq⟩
  have hca : ∀ q, InRange c.ca 24 q → ClB c q := fun q hq ↦ ⟨(c.ca, 456), by simp, Nat.lt_of_lt_of_le hq (by show 24 ≤ 456; decide)⟩
  have hcaN : c.ca.toNat + 456 ≤ 2 ^ 64 := (he.rsOk (c.ca, 456) (by simp [OCall.objs])).1
  have g1 : Reg1 c.dc st.data (c.ia, 72) := R0.clb_reg he (by decide) (he.rsOk (c.ia, 72) (by simp [OCall.objs])).1 hia
  have g2 : Reg1 c.dc st.data (c.ca, 24) := R0.clb_reg he (by decide) (by show c.ca.toNat + 24 ≤ 2 ^ 64; omega) hca
  have rdI : ∀ {o v : Nat}, o + 8 ≤ 72 → WordAt c.m0.dmem (c.ia + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (c.ia + BitVec.ofNat 64 o) 8 v := fun {o v} ho h ↦ h.of_agree fun i hi ↦ by
    rw [Prove.add_add_ofNat]; exact R0.claim_get he (hia _ (inRange_of_lt _ (by omega)))
  have rdC : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt c.m0.dmem (c.ca + BitVec.ofNat 64 o) 8 v → WordAt st.data.dmem (c.ca + BitVec.ofNat 64 o) 8 v := fun {o v} ho h ↦ h.of_agree fun i hi ↦ by
    rw [Prove.add_add_ofNat]; exact R0.claim_get he (hca _ (inRange_of_lt _ (by omega)))
  have pbq : ptq = c.pb.1.toNat := (wordAt_of_natAt ptw).2.symm.trans p2.2
  have pbc : c.cl.point.length ≤ c.pb.2 := by rw [← p1.2, (wordAt_of_natAt (by assumption : ProverAsm.Statement.NatAt _ c.m0.dmem c.ca 8 _)).2]; exact ptc
  have hpt := he.facts.point
  subst pbq
  obtain ⟨psN, psE⟩ := slice_at pts
  set xs := c.cl.point.take c.P with hxs
  have hxl : xs.length = c.P := by rw [hxs, List.length_take]; omega
  have hpb : ∀ q, InRange c.pb.1 (24 * c.P) q → ClB c q := fun q hq ↦ ⟨vecBlock c.pb, by
    have : c.pb.2 ≠ 0 := by omega
    simp [Prove.claimBlocks, this], Nat.lt_of_lt_of_le hq (by show 24 * c.P ≤ 24 * c.pb.2; omega)⟩
  have psN' : NoWrap c.pb.1 (24 * c.P) := by unfold NoWrap at psN ⊢; omega
  -- The instance's vectors are moved.
  set env := VEnv st.data c.dc [(c.ia, 72), (c.ca, 24)] [1, 2] (fun _ ↦ 0) with henv
  have ld1 : ∀ {o v : Nat}, o + 8 ≤ 72 → WordAt c.m0.dmem (c.ia + BitVec.ofNat 64 o) 8 v → (Sym.load 1 o 8).eval env = BitVec.ofNat 64 v := fun {o v} ho h ↦ ProverX64V3Clmul.Trace.eval_load (r := 1) (off := o) (by rw [Env.base_eq (b := c.ia) (n := 72) rfl]; exact rdI ho h)
  have ld2 : ∀ {o v : Nat}, o + 8 ≤ 24 → WordAt c.m0.dmem (c.ca + BitVec.ofNat 64 o) 8 v → (Sym.load 2 o 8).eval env = BitVec.ofNat 64 v := fun {o v} ho h ↦ ProverX64V3Clmul.Trace.eval_load (r := 2) (off := o) (by rw [Env.base_eq (b := c.ca) (n := 24) rfl]; exact rdC ho h)
  have e0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hinst := he.facts.inst
  have q0 := ld1 (o := 0) (by decide) (by rw [e0]; exact v2)
  have q8 := ld1 (o := 8) (by decide) v3
  have q16 := ld1 (o := 16) (by decide) (wordAt_of_natAt suL)
  have q24 := ld1 (o := 24) (by decide) v5
  have q32 := ld1 (o := 32) (by decide) v6
  have q40 := ld1 (o := 40) (by decide) (by have := wordAt_of_natAt cwL; rwa [show ProverAsm.Statement.at' (ProverAsm.Statement.at' c.ia 24) 16 = c.ia + BitVec.ofNat 64 40 by unfold ProverAsm.Statement.at'; rw [BitVec.add_assoc]; rfl] at this)
  have q48 := ld1 (o := 48) (by decide) v8
  have q56 := ld1 (o := 56) (by decide) v9
  have q64 := ld1 (o := 64) (by decide) (by have := wordAt_of_natAt bwL; rwa [show ProverAsm.Statement.at' (ProverAsm.Statement.at' c.ia 48) 16 = c.ia + BitVec.ofNat 64 64 by unfold ProverAsm.Statement.at'; rw [BitVec.add_assoc]; rfl] at this)
  have t8 := ld2 (o := 8) (by decide) p2
  have t16 := ld2 (o := 16) (by decide) (wordAt_of_natAt ptl)
  rw [show c.mv.ai.sums.toList.length / 2 = c.n by rw [Array.length_toList, hinst.size]; exact Nat.mul_div_cancel _ (by decide)] at q16
  rw [Array.length_toList, hinst.sizes.1] at q40
  rw [Array.length_toList, hinst.sizes.2] at q64
  rw [hpt] at t16
  have pkE : pkS.eval env = BitVec.ofNat 64 c.P := by
    show BitVec.ofNat 64 18446744073709551612 + reg st.data .r14 = _
    rw [H.r14, ← BitVec.ofNat_add, ← hP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hcb : c.mv.cb.2 < 2 ^ 64 := v5.2 ▸ wordOf_lt_pow _ _ 8
  have hbb : c.mv.bb.2 < 2 ^ 64 := v8.2 ▸ wordOf_lt_pow _ _ 8
  have hsb : c.mv.sb.2 < 2 ^ 64 := v2.2 ▸ wordOf_lt_pow _ _ 8
  have hn : c.n < 2 ^ 56 := Nat.pow_lt_pow_right (by decide) hnv
  refine A0.goW hp he [(c.ia, 72), (c.ca, 24)] (fun _ ↦ 0) (ro := [1, 2]) (dead := [(pgC, true)]) h1Run ⟨rfl, rfl, trivial⟩ rfl ⟨g1, g2, trivial⟩ (ap_ro (by simp; omega)) ⟨?_, ?_, trivial⟩ trivial trivial trivial ⟨frAl_ok he, trivial⟩ ⟨?_, trivial⟩
    ⟨ours0 rfl, trivial⟩ ⟨fun s1 A1 W1 ↦ ?_, trivial⟩
  · show reg st.data .rbp = env.base 1 + BitVec.ofInt 64 0
    rw [H.rbp, Env.base_eq (b := c.ia) (n := 72) rfl]; exact (BitVec.add_zero _).symm
  · show reg st.data .rbx = env.base 2 + BitVec.ofInt 64 0
    rw [H.rbx, Env.base_eq (b := c.ca) (n := 24) rfl]; exact (BitVec.add_zero _).symm
  · show (!CmpOp.apply .ult .W64 (pkS.eval env) ((Sym.load 2 16 8).eval env) && !CmpOp.apply .eq .W64 (pkS.eval env) ((Sym.load 2 16 8).eval env)) ≠ true
    rw [pkE, t16, ProverX64V3Clmul.Trace.ult_apply (by omega) (by omega), decide_eq_true (by omega), Bool.not_true, Bool.false_and]
    exact Bool.false_ne_true
  have Y1 : Stay c ((inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (56, 64), (144, 160), (504, 512), (592, 616)] st.data.dmem s1.data.dmem := stay_of he R0 W1.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have f1 : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ toH1R.words → v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → FW c s1.data o y := fun {o v y} hm hy hl ↦ by
    have := W1.fw hm hy
    rw [FW, of_eq]; rwa [nat64 hl] at this
  have L1 : FWL c s1.data (midW1 c) := .cons (f1 (by simp [toH1R]) q32 (BitVec.isLt _)) (.cons (f1 (by simp [toH1R]) q24 hcb) (.cons (f1 (by simp [toH1R]) q56 (BitVec.isLt _)) (.cons (f1 (by simp [toH1R]) q48 hbb)
    (.cons (f1 (by simp [toH1R]) q0 hsb) (.cons (f1 (by simp [toH1R]) q8 (BitVec.isLt _)) (.cons (f1 (by simp [toH1R]) q16 (by omega)) .nil))))))
  have L0 : FWL c st.data (midW0 c inP suP) := by
    obtain ⟨a1, a2, a3, a4, a5⟩ := H.wordsA
    obtain ⟨b1, b2, b3, b4, b5, -, b7⟩ := H.wordsB
    obtain ⟨d1, d2, d3⟩ := H.sums
    exact .cons a1 (.cons a2 (.cons a3 (.cons a4 (.cons a5 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b7 (.cons H.nv (.cons d1 (.cons d2 (.cons d3 .nil))))))))))))))
  have k1 : reg s1.data .r12 = 4096#64 ∧ reg s1.data .r15 = 4096#64 ∧ reg s1.data .r13 = c.ea ∧ reg s1.data .rbx = c.of 680 :=
    ⟨(W1.regs (.r12, .load 1 64 8) (by simp [toH1R])).trans q64, (W1.regs (.r15, .load 1 40 8) (by simp [toH1R])).trans q40, (W1.regs (.r13, .reg .r13) (by simp [toH1R])).trans H.r13, (W1.regs (.rbx, .ptr 0 696) (by simp [toH1R])).trans ((ev_ptrV 696).trans (of_eq c 680).symm)⟩
  refine A1.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 761)).toBitVec (dead := []) h2Run trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s2 W2 _ ↦ ?_, trivial⟩
  have A2 := W2.call he A1 (ours0 rfl) rfl rfl
  have Y2 : Stay c ((inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16)] s1.data.dmem s2.data.dmem := stay_of he A1.run W2.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have k2 : ∀ r ∈ [Reg64.rdi, .rsi, .rdx, .rbx, .r12, .r13, .r15], reg s2.data r = reg s1.data r := fun r hr ↦ W2.regs (r, .reg r) (List.mem_map.mpr ⟨r, hr, rfl⟩)
  have R2 := A2.run
  have hat : ProverX64V3Clmul.Mle.EqEval.EsAt s2.data.dmem c.pb.1 xs := fun j hj ↦ by
    have hj' := hj
    rw [hxl] at hj'
    have h1 := psE j (by omega)
    have h2 : c.cl.point.getD j 0 = xs[j] := by simp [hxs, List.getD, List.getElem?_eq_getElem (show j < c.cl.point.length by omega)]
    rw [h2] at h1
    exact eAt_agree h1 fun t ht ↦ by rw [Prove.add_add_ofNat]; exact R2.claim_get he (hpb _ (inRange_of_lt _ (by omega)))
  -- The packs' equality table.
  refine A2.eqTable (Sc := Sc) heq hSc he (h0.trans (W1.reach.trans W2.reach)) first_calls.1 (xs := xs) (by omega) (by rw [hxl]; exact hS) (o := 696) ((k2 .rdi (by simp)).trans ((W1.regs (.rdi, .ptr 0 696) (by simp [toH1R])).trans (ev_ptrV 696))) (by decide) (by decide)
    (a := c.pb.1) ((k2 .rsi (by simp)).trans ((W1.regs (.rsi, .load 2 8 8) (by simp [toH1R])).trans (t8.trans (by simp)))) ((k2 .rdx (by simp)).trans ((W1.regs (.rdx, pkS) (by simp [toH1R])).trans (by rw [hxl]; exact pkE)))
    (by rw [hxl]; exact R2.rs_area he A2.rsp A2.df hS psN' fun q hq ↦ clb_rs (hpb q hq)) (.inl (by
      rw [hxl]
      have hfN : NoWrap (c.l + BitVec.ofNat 64 696) 24 := by have := of_noWrap (c := c) he (o := 680) (n := 24) (by decide) (by decide); rwa [of_eq] at this
      refine apartB (a := (c.l + BitVec.ofNat 64 696, 24)) (b := (c.pb.1, 24 * c.P)) hfN psN' (by show 0 < 24; decide) (by show 0 < 24 * c.P; omega) fun q hq hq' ↦ ?_
      obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
      have hj : j < 24 := hj
      refine (he.rsOff _ (clb_rs (hpb _ hq'))).1 (he.stk_ret ?_)
      have := he.frameOk.1.frame_stack (o := 696 + j) (show _ < 840 by omega)
      rw [Prove.add_add_ofNat]; exact this)) hat fun s3 σ3 lines3 pkP A3 K3 w1 w2 w3 ev3 _ B3 r3 ↦ ?_
  rw [hxl] at A3 w1 w3 ev3
  have Y3 : Stay c ((inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (696, 720)] s2.data.dmem s3.data.dmem := ⟨K3.lst.frame, B3⟩
  have L2 : FWL c s3.data (midW2 c pkP) := .cons (by rw [FW, of_eq]; exact w1) (.cons (by rw [FW, of_eq]; exact w2) (.cons (by rw [FW, of_eq]; exact w3) .nil))
  have L3a : FWL c s3.data (midW0 c inP suP ++ midW1 c) := ((L0.keep Y1 rfl).append L1).keep ((Y2.mono (fun _ h ↦ h) (by decide)).trans Y3) rfl
  have k3 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s3.data r = reg s1.data r := fun r hr ↦ by
    have : calleeSaved r = true ∧ r ∈ [Reg64.rdi, .rsi, .rdx, .rbx, .r12, .r13, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp⟩
    exact (K3.regs r this.1).trans (k2 r this.2)
  have pkV : EsF s3.data.dmem pkP (2 ^ c.P) fun i ↦ c.pack.getD i 0 := fun i hi ↦ by
    have := ev3 i hi
    rwa [← ProverAsm.Mle.eqTable_getD xs (by rw [hxl]; exact hi)] at this
  -- The point's buffer.
  have f8 := L3a (8, c.nv) (by simp [midW0])
  have f8 : WordAt s3.data.dmem (c.l + BitVec.ofNat 64 24) 8 c.nv := by have h := f8; simp only [FW] at h; rw [of_eq] at h; exact h
  obtain ⟨m1, m2⟩ := A3.got he (f := "malloc") (by decide)
  have ptE : ∀ {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64}, (Sym.bin .add .W64 ptB (.bin .mul .W64 ptB (.lit 2))).eval (VEnv s3.data c.dc rs ro vs ret) = BitVec.ofNat 64 (24 * c.nv) := by
    intro rs ro vs ret
    have h : ptB.eval (VEnv s3.data c.dc rs ro vs ret) = BitVec.ofNat 64 (8 * c.nv) := by
      show UnOp.apply .trunc .W32 ((Sym.load 0 24 8).eval _ * BitVec.ofNat 64 8) = _
      rw [ev_loadV f8, ← BitVec.ofNat_mul]
      apply BitVec.eq_of_toNat_eq
      simp only [UnOp.apply, NativeRustcX64.Sym.low, NativeRustcX64.Sym.ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    show ptB.eval _ + ptB.eval _ * BitVec.ofNat 64 2 = _
    rw [h, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    exact congrArg _ (by omega)
  refine A3.go hp he [(gotAddr "malloc", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 768)).toBitVec (dead := []) h3Run ⟨rfl, trivial⟩ ⟨m1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact m2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "malloc" rfl rfl, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s4 W4 _ ↦ ?_, fun s4 W4 _ ↦ ?_, trivial⟩
  · have h : decide ((Sym.load 0 24 8).eval _ &&& (Sym.load 0 24 8).eval _ = BitVec.ofNat 64 0) = true := W4.conds (nvC, true) (by simp [toHdR])
    rw [ev_loadV f8, BitVec.and_self, decNat (by omega) (by decide), decide_eq_true_eq] at h
    omega
  have A4 := W4.call he A3 (ours0 rfl) rfl rfl
  have i3 : ∀ b ∈ (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken, b ∈ (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken := fun _ h ↦ h
  have Y4 : Stay c ((pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16)] s3.data.dmem s4.data.dmem := stay_of he A3.run W4.lst (fun _ h ↦ h) i3 fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  refine A4.mallocA L hp he (r3.trans W4.reach) (n := 24 * c.nv) (by rw [(W4.regs (.rdi, .bin .add .W64 ptB (.bin .mul .W64 ptB (.lit 2))) (by simp [toH3])).trans ptE, nat64 (by omega)]) (by omega) first_calls.2.1 (v := 8) (by decide) ptNull fun s5 σ5 A5 hne5 hal5 K5 _ B5 r5 ↦ ?_
  have Y5 : Stay c ((pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16)] s4.data.dmem s5.data.dmem := ⟨K5.lst.frame, B5⟩
  set ptP := reg s5.data .rax with hptP
  have k5 : ∀ r ∈ [Reg64.rbx, .r12, .r13, .r15], reg s5.data r = reg s1.data r := fun r hr ↦ by
    have h1 : calleeSaved r = true ∧ (r, Sym.reg r) ∈ toH3.regs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨rfl, by simp [toH3, same]⟩
    exact (K5.regs r h1.1).trans ((W4.regs _ h1.2).trans (k3 r hr))
  have bp5 : reg s5.data .rbp = BitVec.ofNat 64 c.nv := (K5.regs .rbp rfl).trans ((W4.regs (.rbp, .load 0 24 8) (by simp [toH3])).trans (ev_loadV f8))
  -- The captures; the rows' buffer.
  obtain ⟨m1, m2⟩ := A5.got he (f := "malloc") (by decide)
  obtain ⟨u1, u2⟩ := A5.run.caWord he
  have shE : ∀ {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64}, (Sym.bin .shl .W64 (.lit 96) (.reg .rbp)).eval (VEnv s5.data c.dc rs ro vs ret) = BitVec.ofNat 64 (96 * c.n) := by
    intro rs ro vs ret
    show BinOp.apply .shl .W64 (BitVec.ofNat 64 96) (reg s5.data .rbp) = _
    rw [bp5, ProverX64V3Clmul.Trace.shl_apply _ _ (by omega)]
    exact congrArg _ (Nat.mul_comm _ _)
  refine A5.go hp he [(gotAddr "malloc", 8), (c.argP, 8)] [1, 2] (fun _ ↦ 0) (Host.addrOf (k + 802)).toBitVec (dead := []) h4Run ⟨rfl, rfl, trivial⟩ ⟨m1, u1, trivial⟩ (ap_ro (by simp; omega)) trivial ⟨by exact m2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "malloc" rfl rfl, ?_, trivial⟩ trivial ⟨rfl, trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s6 W6 _ ↦ ?_, fun s6 W6 _ ↦ ?_, fun s6 W6 _ ↦ ?_, trivial⟩
  · show c.l + BitVec.ofInt 64 896 = Env.base _ 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := c.argP) (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 896 = 896#64 from rfl]
    unfold OCall.l OCall.of OCall.argP
    bv_omega
  rotate_left
  · have h : (CmpOp.apply .ult .W64 (reg s5.data .rbp) (BitVec.ofNat 64 56) || CmpOp.apply .eq .W64 (reg s5.data .rbp) (BitVec.ofNat 64 56)) = false := W6.conds (rwC, false) (by simp [toHdR])
    rw [bp5, ProverX64V3Clmul.Trace.ult_apply (by omega) (by decide), decide_eq_true hnv] at h
    cases h
  · have h : (!decide (reg s5.data .rax &&& reg s5.data .rax = BitVec.ofNat 64 0)) = false := W6.conds (.not raxC, false) (by simp [toHdR])
    rw [BitVec.and_self, Bool.not_eq_false', decide_eq_true_eq] at h
    exact absurd h hne5
  have A6 := W6.call he A5 (ours0 rfl) rfl rfl
  have i5 : ∀ b ∈ (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken, b ∈ (ptP, 24 * c.nv) :: (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken := fun _ h ↦ List.mem_cons_of_mem _ h
  have Y6 : Stay c ((pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (272, 320), (344, 368)] s5.data.dmem s6.data.dmem := stay_of he A5.run W6.lst (fun _ h ↦ h) i5 fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have f6 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toH4.words → v.eval _ = y → FW c s6.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W6.fw hm hy
  have fp : ∀ {o o' : Nat}, (0, o + 16, Sym.ptr 0 (.ofNat (o' + 16))) ∈ toH4.words → FW c s6.data o (c.of o').toNat := fun {o o'} hm ↦ f6 hm ((ev_ptrV (o' + 16)).trans (of_eq c o').symm)
  have L6 : FWL c s6.data (midW3 c ptP) := .cons (by have := f6 (o := 328) (v := .reg .rbp) (by simp [toH4]) bp5; rwa [nat64 (by omega)] at this) (.cons (f6 (v := .reg .rax) (by simp [toH4]) rfl) (.cons (f6 (v := .lit 0) (y := 0#64) (by simp [toH4]) rfl)
    (.cons (f6 (v := .load 2 0 8) (by simp [toH4]) ((ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 0) (by rw [Env.base_eq (b := c.argP) (n := 8) rfl, e0]; exact u2)).trans (by simp)))
      (.cons (f6 (v := .reg .rbx) (by simp [toH4]) ((k5 _ (by simp)).trans k1.2.2.2)) (.cons (f6 (v := .reg .r13) (by simp [toH4]) ((k5 _ (by simp)).trans k1.2.2.1)) (.cons (fp (o' := 712) (by simp [toH4])) (.cons (fp (o' := 736) (by simp [toH4])) (.cons (fp (o' := 576) (by simp [toH4])) .nil))))))))
  have Y36 : Stay c ((pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (272, 320), (344, 368)] s3.data.dmem s6.data.dmem := ((Y4.trans Y5).mono (fun _ h ↦ h) (by decide)).trans Y6
  have L6a : FWL c s6.data (midW0 c inP suP ++ midW1 c ++ midW2 c pkP ++ midW3 c ptP) := ((L3a.append L2).keep Y36 rfl).append L6
  refine A6.malloc L hp he (r5.trans W6.reach) (n := 96 * c.n) (by rw [(W6.regs (.rdi, .bin .shl .W64 (.lit 96) (.reg .rbp)) (by simp [toH4])).trans shE, nat64 (by omega)]) (by have : 0 < c.n := Nat.two_pow_pos _; omega) first_calls.2.2 (v := 8) (by decide) rwNull fun s7 σ7 A7 hne7 K7 _ B7 r7 ↦ ?_
  have Y7 : Stay c ((ptP, 24 * c.nv) :: (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16)] s6.data.dmem s7.data.dmem := ⟨K7.lst.frame, B7⟩
  set rwP := reg s7.data .rax with hrwP
  have k7 : ∀ r ∈ [Reg64.rbp, .r12, .r15], reg s7.data r = reg s5.data r := fun r hr ↦ by
    have h1 : calleeSaved r = true ∧ (r, Sym.reg r) ∈ toH4.regs := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, by simp [toH4, same]⟩
    exact (K7.regs r h1.1).trans (W6.regs _ h1.2)
  have L7a := L6a.keep (Y7.mono (bl' := (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) (fun _ h ↦ List.mem_cons_of_mem _ h) fun _ h ↦ h) rfl
  have f544 : WordAt s7.data.dmem (c.l + BitVec.ofNat 64 560) 8 c.n := by
    have h := L7a (544, c.n) (by simp [midW0])
    simp only [FW] at h; rw [of_eq] at h; exact h
  -- The view.
  refine A7.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 798)).toBitVec (dead := []) h5Run trivial trivial ap_nil trivial trivial trivial trivial trivial ⟨rfl, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s8 W8 _ ↦ ?_, fun s8 W8 B8 ↦ ?_, trivial⟩
  · have h : decide (reg s7.data .rax &&& reg s7.data .rax = BitVec.ofNat 64 0) = true := W8.conds (raxC, true) (by simp [toHn])
    rw [BitVec.and_self, decide_eq_true_eq] at h
    exact absurd h hne7
  have A8 : AtL k c lines3 ((rwP, 96 * c.n) :: (ptP, 24 * c.nv) :: (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) sp pf pv σ7 821 s8 := ⟨B8, W8.stop⟩
  have i7 : ∀ b ∈ (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken, b ∈ (rwP, 96 * c.n) :: (ptP, 24 * c.nv) :: (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken := fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  have Y8 : Stay c ((pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (32, 40), (104, 128), (416, 432), (440, 448), (512, 536)] s7.data.dmem s8.data.dmem := stay_of he A7.run W8.lst (fun _ h ↦ h) i7 fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have f9 : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ toH5.words → v.eval _ = y → FW c s8.data o y.toNat := fun {o v y} hm hy ↦ by rw [FW, of_eq]; exact W8.fw hm hy
  have fp : ∀ {o o' : Nat}, (0, o + 16, Sym.ptr 0 (.ofNat (o' + 16))) ∈ toH5.words → FW c s8.data o (c.of o').toNat := fun {o o'} hm ↦ f9 hm ((ev_ptrV (o' + 16)).trans (of_eq c o').symm)
  have L8 : FWL c s8.data (midW4 c rwP) := .cons (f9 (v := .reg .rax) (by simp [toH5]) rfl) (.cons (f9 (v := .reg .rax) (by simp [toH5]) rfl) (.cons (f9 (v := .lit 1024) (y := 1024#64) (by simp [toH5]) rfl)
    (.cons (by have := f9 (o := 104) (v := .load 0 560 8) (by simp [toH5]) (ev_loadV f544); rwa [nat64 (by omega)] at this) (.cons (fp (o' := 424) (by simp [toH5])) (.cons (fp (o' := 88) (by simp [toH5])) (.cons (fp (o' := 256) (by simp [toH5])) (.cons (fp (o' := 400) (by simp [toH5])) .nil)))))))
  have Y38 : Stay c ((pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (32, 40), (104, 128), (272, 320), (344, 368), (416, 432), (440, 448), (512, 536)] s3.data.dmem s8.data.dmem :=
    (Y36.mono (fun _ h ↦ h) (by decide)).trans ((Y7.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide)).trans (Y8.mono (fun _ h ↦ h) (by decide)))
  have Y08 : Stay c ((inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken) [(0, 16), (32, 40), (56, 64), (104, 128), (144, 160), (272, 320), (344, 368), (416, 432), (440, 448), (504, 512), (512, 536), (592, 616), (696, 720)] st.data.dmem s8.data.dmem :=
    (Y1.mono (fun _ h ↦ h) (by decide)).trans ((Y2.mono (fun _ h ↦ h) (by decide)).trans ((Y3.mono (fun _ h ↦ h) (by decide)).trans (Y38.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (by decide))))
  have hz : c.inputsT.toList.length = 4096 := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
  have hsz : c.inSums.toList.length = c.n := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_stepSums ..).trans (by simp [OCall.shape, ProverAsm.Model.KeccakGkr.Shape.n])
  have hpm : ((rwP, 96 * c.n) :: (ptP, 24 * c.nv) :: (pkP, 24 * 2 ^ c.P) :: (inP, 98304) :: (suP, 24 * c.n) :: c.mv.taken : List Region).Perm ((⟨inP, suP, pkP, ptP, rwP⟩ : StepPtrs).blocks c c.n) := perm5 _ _ _ _ _ _
  refine cont s8 σ7 lines3 ⟨inP, suP, pkP, ptP, rwP⟩ rfl (hal5 (by omega)) ?_ A8.pc (r7.trans W8.reach)
  exact
    { body := (A8.permB hpm).body
      r12 := (W8.regs (.r12, .reg .r12) (by simp [toH5, same])).trans ((k7 _ (by simp)).trans ((k5 _ (by simp)).trans k1.1))
      r15 := (W8.regs (.r15, .reg .r15) (by simp [toH5, same])).trans ((k7 _ (by simp)).trans ((k5 _ (by simp)).trans k1.2.1))
      rbp := (W8.regs (.rbp, .reg .rbp) (by simp [toH5, same])).trans ((k7 _ (by simp)).trans bp5)
      words := (L7a.keep Y8 rfl).append L8
      gammaAt := Y08.es rfl H.wordsB.gamma
      nz := hne7
      inputs := Y08.blk (b := (inP, 98304)) (by simp) (by rw [hz]) H.inputs
      sumsAt := Y08.blk (b := (suP, 24 * c.n)) (by simp) (by rw [hsz]) H.sumsAt
      packAt := fun i hi ↦ eAt_agree (pkV i hi) fun t ht ↦ by
        rw [Prove.add_add_ofNat]
        exact Y38.bl (pkP, 24 * 2 ^ c.P) (List.mem_cons_self ..) _ (inRange_of_lt _ (by omega))
      held := Y08.held (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) H.held
      drive := H.drive }

end

end

#guard_axioms SumsCut.toMid

end ProverX64V3Clmul.KeccakGkr.OpenFn
