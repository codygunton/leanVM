module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextHead
public import ProverX64V3Clmul.KeccakGkr.OpenFn.Round.NextJob
import ProverAsm.Heavy

/-!
# The end of the rounds over the step (x86-64)

When one row is left the code copies its two weights to the frame and the point's header to other words, and frees the row and what the rounds read: `eq`, the packs' table, the inputs' sums and the instance's
(directives `1840` to `1883`).

- `AtCall.freeAt`, `AtL.free`: a block of the run is freed, and a stretch that tests its capacity and frees it;
- `LastRow`: the state at `1840`, with one row left;
- `LastRow.finish`: to the state `StepsCut`.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Statement.Bus (EsAt)
open ProverAsm.Model.KeccakGkr.Stage (OpenInput StepState)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (drive eq_add_of_inRange inRange_of_lt vecBlock pairBlock)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (code jumpTargets)
open ProverX64V3Clmul.KeccakGkr.ProveLayer.Round (ranOk_get decNat nat64)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- **One row is left** (directive 1840): all variables of the steps are bound. -/
structure LastRow [Kraken.Labels] (c : OCall) (lines : Nat → BitVec 64 × Nat) (P : StepPtrs) (x : StepState) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σc : RtState) (m : MachineData) : Prop where
  body : Body c lines (P.blocks c 1) sp pf pv σc m
  words : RoundWords c P x.gamma c.nv m
  rdi : reg m .rdi = P.rwP
  inputs : EsAt m.dmem P.inP c.inputsT.toList
  pointAt : EsAt m.dmem P.ptP x.rs
  rowsAt : EsAt m.dmem P.rwP (x.rows 1)
  held : HeldAs c c.tabs m
  drive : drive (c.input.openSteps c.nv) c.sp c.pf = some (x, sp, pf)

/-! ## The walks' ends -/

/-- A capacity that is not zero. -/
def toCd (i : Nat) (b : SBool) : To where
  stop := .at i
  conds := [(b, true)]
  fr := [(0, 840)]
/-- At `free` of `v`, the registers `ks` kept. -/
def toFrR (j : Nat) (v : Sym) (ks : List Reg64) : To where
  stop := .call "free" j
  rsp := 8
  regs := (.rdi, v) :: same ks
abbrev zrS (r : Reg64) : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg r) (.reg r)) (.lit 0)

/-- The two weights and the point's header are copied. -/
def toL1 : To where
  stop := .at 1856
  regs := [(.rdi, .reg .rdi)]
  words := [(0, 136, .load 0 360 8), (0, 96, .load 0 352 8), (0, 384, .load 0 344 8), (0, 584, .load 1 40 8), (0, 264, .load 1 32 8), (0, 256, .load 1 24 8), (0, 184, .load 1 16 8), (0, 88, .load 1 8 8), (0, 80, .load 1 0 8)]
  fr := [(80, 104), (136, 144), (184, 192), (256, 272), (384, 392), (584, 592)]
def toL0 : To where
  stop := .call "free" 1857
  rsp := 8
  regs := [(.rdi, .reg .rdi)]
abbrev eaC : SBool := .cmp .eq .W64 (.load 3 0 8) (.lit 0)
def toL2 : To where
  stop := .call "free" 1868
  rsp := 8
  regs := [(.rdi, .load 3 8 8), (.rbx, .load 0 600 8), (.rbp, .load 0 696 8), (.r12, .load 0 592 8), (.r13, .load 0 728 8), (.r14, .load 0 736 8), (.r15, .load 0 704 8)]

/-- What the stretch writes of the frame. -/
abbrev lastR : List (Nat × Nat) := [(0, 16), (80, 104), (136, 144), (184, 192), (256, 272), (384, 392), (584, 592)]

/-- The start of a walk to `free`. -/
def freeS (rs : List Nat) (al : List (Sym × Nat × Int)) : SState :=
  vS (8 :: rs) ((List.range (rs.length + 1)).map (· + 1)) [(.rsp, .ptr 0 16)] [⟨1, 0, 8, .label "free"⟩] [] ((.label "free@GOTPCREL", 1, 0) :: al)

end

public section

theorem l1Run : ∃ lv, run code jumpTargets [1856] 1840 (withB [frAl] (withV [] (vS [48] [1] [(.rsp, .ptr 0 16)] [] [] [(.reg .rdi, 1, 0)]))) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toL1].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem l0Run : ∃ lv, run code jumpTargets [] 1856 (freeS [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toL0].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem l2Run : ∃ lv, run code jumpTargets [1868] 1857 (freeS [8, 24] [(.ptr 0 904, 2, 0), (.load 2 0 8, 3, 0)]) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCd 1868 eaC, toL2].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem l3Run : ∃ lv, run code jumpTargets [1873] 1868 (freeS [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCd 1873 (zrS .rbp), toFrR 1873 (.reg .r15) [.rbx, .r12, .r13, .r14]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem l4Run : ∃ lv, run code jumpTargets [1878] 1873 (freeS [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCd 1878 (zrS .r13), toFrR 1878 (.reg .r14) [.rbx, .r12]].any (·.ok lf)) = true := ranOk_get (by heavy_decide)
theorem l5Run : ∃ lv, run code jumpTargets [1883] 1878 (freeS [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCd 1883 (zrS .r12), toFrR 1883 (.reg .rbx) []].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

section
variable [Host] {k S i j : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {l1 l2 : List Region} {b : Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {R : MachineState → Prop} {P : StepPtrs} {x : StepState}

omit [Host] in
/-- The words that the cuts after the rounds have too. -/
theorem RoundWords.rest [Kraken.Labels] {g : E} {r : Nat} {bl : List Region} {dr : List (Nat × Nat)} {m m' : MachineData} (h : RoundWords c P g r m) (Y : Stay c bl dr m.dmem m'.dmem)
    (ho : ((rwOff.all fun o ↦ decide (o = 120) || okF dr o 8) && okF dr 736 24) = true) : WordsA c P.inP m' ∧ WordsB c g m' ∧ WordsC c m' ∧ WordsD c m' ∧ (FW c m' 576 c.mv.sb.2 ∧ FW c m' 584 c.mv.sb.1.toNat) ∧
      (FW c m' 680 (2 ^ c.P) ∧ FW c m' 688 P.pkP.toNat) ∧ FW c m' 712 c.n ∧ FW c m' 720 P.suP.toNat := by
  rw [Bool.and_eq_true, List.all_eq_true] at ho
  have t : ∀ {o v : Nat}, o ∈ rwOff ∧ o ≠ 120 → FW c m o v → FW c m' o v := fun hm hw ↦ Y.fw (by simpa [hm.2] using ho.1 _ hm.1) hw
  obtain ⟨⟨a1, a2, a3, a4, a5⟩, ⟨b1, b2, b3, b4, b5, b6, b7⟩, ⟨c1, c2, c3, c4⟩, ⟨d1, d2, d3⟩, -, -, -, ⟨g1, g2⟩, ⟨h1, h2⟩, i1, i2⟩ := h
  exact ⟨⟨t (by decide) a1, t (by decide) a2, t (by decide) a3, t (by decide) a4, t (by decide) a5⟩, ⟨t (by decide) b1, t (by decide) b2, t (by decide) b3, t (by decide) b4, t (by decide) b5, Y.es ho.2 b6, t (by decide) b7⟩,
    ⟨t (by decide) c1, t (by decide) c2, t (by decide) c3, t (by decide) c4⟩, ⟨t (by decide) d1, t (by decide) d2, t (by decide) d3⟩, ⟨t (by decide) g1, t (by decide) g2⟩, ⟨t (by decide) h1, t (by decide) h2⟩, t (by decide) i1, t (by decide) i2⟩

/-- A block of the run is smaller than the address space: it has no byte of the frame. -/
theorem blk_small {bl : List Region} {m : MachineData} (he : OEntry c) (R : ORun c lines bl sp pf pv σ m) {b : Region} (hb : b ∈ bl) : b.2 < 2 ^ 64 := by
  by_contra h
  have hq : InRange b.1 b.2 (c.dc.base + BitVec.ofNat 64 16) := Nat.lt_of_lt_of_le (BitVec.isLt _) (Nat.not_lt.mp h)
  exact (R.block_off he hb hq).1 (he.stk_ret (he.frameOk.1.frame_stack (show 16 < 840 by decide)))

/-- **A block of the run is freed.** -/
theorem AtCall.freeAt (L : Lib c S) (he : OEntry c) (h0 : Reaches s st) (H : AtCall k c lines (l1 ++ b :: l2) sp pf pv σ "free" j st) (hdi : reg st.data .rdi = b.1)
    (cont : ∀ st' σ', AtL k c lines (l1 ++ l2) sp pf pv σ' j st' → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Stay c (l1 ++ l2) [(0, 16)] st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hb : b ∈ l1 ++ b :: l2 := List.mem_append_right _ (List.mem_cons_self ..)
  obtain ⟨-, h2, h3⟩ := List.pairwise_append.mp H.run.blApart
  refine H.free L he h0 hdi hb (bl' := l1 ++ l2) ((List.Sublist.refl _).append (List.sublist_cons_self ..)) (fun h ↦ ?_) fun st' σ' A K B hr ↦ cont st' σ' A K.regs ⟨K.lst.frame, B⟩ hr
  rcases List.mem_append.mp h with h | h
  · exact H.run.blk_ne he (h3 b h b (List.mem_cons_self ..)) hb rfl
  · exact H.run.blk_ne he ((List.pairwise_cons.mp h2).1 b h) hb rfl

/-- **A stretch that frees a block** if its capacity is not zero, which it is not. -/
theorem AtL.free (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (h0 : Reaches s st) (H : AtL k c lines (l1 ++ b :: l2) sp pf pv σ i st) {cap p : Reg64} {ks : List Reg64} {u : Nat}
    (hw : ∃ lv, run code jumpTargets [u] i (freeS [] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toCd u (zrS cap), toFrR j (.reg p) ks].any (·.ok lf)) = true) (hc : reg st.data cap ≠ 0) (hdi : reg st.data p = b.1)
    (hks : ∀ r ∈ ks, calleeSaved r = true)
    (cont : ∀ st' σ', AtL k c lines (l1 ++ l2) sp pf pv σ' j st' → (∀ r ∈ ks, reg st'.data r = reg st.data r) → Stay c (l1 ++ l2) [(0, 16)] st.data.dmem st'.data.dmem → Reaches s st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨g1, g2⟩ := H.got he (f := "free") (by decide)
  refine H.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + j)).toBitVec (dead := []) hw ⟨rfl, trivial⟩ ⟨g1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "free" rfl rfl, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s1 W _ ↦ ?_, fun s1 W _ ↦ ?_, trivial⟩
  · have h : decide (reg st.data cap &&& reg st.data cap = BitVec.ofNat 64 0) = true := W.conds (zrS cap, true) (by simp [toCd])
    rw [BitVec.and_self, decide_eq_true_eq] at h
    exact absurd h hc
  have Y : Stay c (l1 ++ l2) [(0, 16)] st.data.dmem s1.data.dmem := stay_of he H.run W.lst (fun _ h ↦ h) (fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun h ↦ List.mem_append_right _ (List.mem_cons_of_mem _ h)) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  refine (W.call he H (ours0 rfl) rfl rfl).freeAt L he (h0.trans W.reach) ((W.regs (.rdi, .reg p) (List.mem_cons_self ..)).trans hdi) fun st' σ' A K Y' hr ↦ cont st' σ' A (fun r h ↦ (K r (hks r h)).trans (W.regs (r, .reg r) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r, h, rfl⟩)))) (Y.trans Y') hr

/-- The address of `eq` among the arguments, as a word of a walk. -/
theorem ORun.eaWord {bl : List Region} {m : MachineData} (he : OEntry c) (h : ORun c lines bl sp pf pv σ m) : Reg1 c.dc m (c.argP + 8#64, 8) ∧ WordAt m.dmem (c.argP + 8#64) 8 c.ea.toNat := by
  obtain ⟨-, -, w, -⟩ := he.pre
  have hm : ∀ i < 8, InRange c.argP 24 (c.argP + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := fun i hi ↦ by rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (by omega)
  obtain ⟨-, hl⟩ := he.l_ok
  obtain ⟨h1, r2, -, -, r5⟩ := he.rsp_toNat
  have h16 := he.rsp16
  refine ⟨⟨by show 0 < 8; decide, fun i hi ↦ by rw [show c.argP + 8#64 = c.argP + BitVec.ofNat 64 8 from rfl, h.args_get he (hm i hi)]; exact he.args_mapped (hm i hi), ?_, fun q hq hin ↦ ?_⟩, ?_⟩
  · show (c.argP + 8#64).toNat + 8 ≤ 2 ^ 64
    unfold OCall.argP
    generalize rspOf c.m0 = x at *
    bv_omega
  · have hin' : InRange c.l 840 q := hin
    have hq' : InRange (c.argP + 8#64) 8 q := hq
    have h2 : (c.argP + 8#64).toNat + 8 ≤ 2 ^ 64 ∧ ((c.argP + 8#64).toNat < 24 ∨ (rspOf c.m0).toNat < (c.argP + 8#64).toNat) := by
      unfold OCall.argP
      generalize rspOf c.m0 = x at *
      constructor <;> bv_omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin' hq'
    omega
  · refine WordAt.of_agree (d := c.m0.dmem) ?_ fun i hi ↦ h.args_get he (hm i hi)
    rw [OCall.argP, BitVec.add_assoc]
    exact w

/-- The address of the claim among the arguments, as a word of a walk. -/
theorem ORun.caWord {bl : List Region} {m : MachineData} (he : OEntry c) (h : ORun c lines bl sp pf pv σ m) : Reg1 c.dc m (c.argP, 8) ∧ WordAt m.dmem c.argP 8 c.ca.toNat := by
  obtain ⟨-, w, -⟩ := he.pre
  have hm : ∀ i < 8, InRange c.argP 24 (c.argP + BitVec.ofNat 64 i) := fun i hi ↦ inRange_of_lt _ (by omega)
  obtain ⟨-, hl⟩ := he.l_ok
  obtain ⟨h1, r2, -, -, r5⟩ := he.rsp_toNat
  have h16 := he.rsp16
  refine ⟨⟨by show 0 < 8; decide, fun i hi ↦ by rw [h.args_get he (hm i hi)]; exact he.args_mapped (hm i hi), ?_, fun q hq hin ↦ ?_⟩, w.of_agree fun i hi ↦ h.args_get he (hm i hi)⟩
  · show c.argP.toNat + 8 ≤ 2 ^ 64
    unfold OCall.argP
    generalize rspOf c.m0 = x at *
    bv_omega
  · have hin' : InRange c.l 840 q := hin
    have hq' : InRange c.argP 8 q := hq
    have h2 : c.argP.toNat + 8 ≤ 2 ^ 64 ∧ (c.argP.toNat < 24 ∨ (rspOf c.m0).toNat < c.argP.toNat) := by
      unfold OCall.argP
      generalize rspOf c.m0 = x at *
      constructor <;> bv_omega
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin' hq'
    omega

/-- **One row left, to the end of the rounds.** -/
theorem LastRow.finish (L : Lib c S) (hp : Placed openCode k) (he : OEntry c) (H : LastRow c lines P x sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 1840)) (h0 : Reaches s st)
    (cont : ∀ st' σ', StepsCut c lines P.inP P.ptP x sp pf pv σ' st'.data → st'.pc = Host.addrOf (k + 1883) → Reaches s st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have A0 := H.body.atL hpc
  have R0 := A0.run
  have m1 : (P.rwP, 96) ∈ P.blocks c 1 := by simp [StepPtrs.blocks]
  have hrw : ((P.rwP, 96 * 1) : Region) = (P.rwP, 96) := rfl
  obtain ⟨g1, g2⟩ := A0.got he (f := "free") (by decide)
  have p1 := H.words.point.1
  have p2 := H.words.point.2.1
  have p3 := H.words.point.2.2
  rw [FW, of_eq] at p1 p2 p3
  have hl4 : (x.rows 1).length = 4 := by simp [StepState.rows]
  have el : ∀ i (hi : i < 2), EAt st.data.dmem (P.rwP + BitVec.ofNat 64 (24 * i)) ((x.rows 1).getD i 0) := fun i hi ↦ by
    have := ProverX64V3Clmul.Mle.MleEval.esAt_of_flatMap H.rowsAt.1 H.rowsAt.2 i (by omega)
    rwa [show (x.rows 1)[i]'(by omega) = (x.rows 1).getD i 0 by simp [List.getD, List.getElem?_eq_getElem (show i < (x.rows 1).length by omega)]] at this
  obtain ⟨a0, a1, a2⟩ := (el 0 (by decide)).at3
  obtain ⟨b0, b1, b2⟩ := (el 1 (by decide)).at3
  rw [Prove.add_add_ofNat] at a0 a1 a2 b0 b1 b2
  have rg : Reg1 c.dc st.data (P.rwP, 48) := ⟨by show 0 < 48; decide, fun i hi ↦ (R0.block_reg he m1).2.1 i (by show i < 96; have : i < 48 := hi; omega), by
    have : P.rwP.toNat + 96 ≤ 2 ^ 64 := (R0.block_reg he m1).2.2.1
    show P.rwP.toNat + 48 ≤ 2 ^ 64; omega, fun q hq ↦ (R0.block_reg he m1).2.2.2 q (Nat.lt_of_lt_of_le hq (show 48 ≤ 96 by decide))⟩
  refine A0.goW hp he [(P.rwP, 48)] (fun _ ↦ 0) (ro := [1]) (dead := []) l1Run ⟨rfl, trivial⟩ rfl ⟨rg, trivial⟩ (ap_one _ _) trivial trivial ⟨?_, trivial⟩ trivial ⟨frAl_ok he, trivial⟩ trivial ⟨ours0 rfl, trivial⟩ ⟨fun s1 A1 W1 ↦ ?_, trivial⟩
  · show reg st.data .rdi = Env.base _ 1 + BitVec.ofInt 64 0
    rw [H.rdi, Env.base_eq (b := P.rwP) (n := 48) rfl]
    exact (BitVec.add_zero _).symm
  have Y1 : Stay c (P.blocks c 1) lastR st.data.dmem s1.data.dmem := stay_of he R0 W1.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have fr : ∀ {o o' v : Nat}, (0, o + 16, Sym.load 0 o' 8) ∈ toL1.words → WordAt st.data.dmem (c.l + BitVec.ofNat 64 o') 8 v → v < 2 ^ 64 → FW c s1.data o v := fun {o o' v} hm hw hv ↦ by
    have := W1.fw hm (ev_loadV hw)
    rw [FW, of_eq]; rwa [nat64 hv] at this
  have rd : ∀ {o o' : Nat} {v : BitVec 64}, (0, o + 16, Sym.load 1 o' 8) ∈ toL1.words → WordAt st.data.dmem (P.rwP + BitVec.ofNat 64 o') 8 v.toNat → FW c s1.data o v.toNat := fun {o o' v} hm hw ↦ by
    rw [FW, of_eq]
    exact W1.fw hm ((ProverX64V3Clmul.Trace.eval_load (r := 1) (off := o') (by rw [Env.base_eq (b := P.rwP) (n := 48) rfl]; exact hw)).trans (by simp))
  have hsz : ∀ {b : Region}, b ∈ P.blocks c 1 → b.2 < 2 ^ 64 := fun hb ↦ blk_small he R0 hb
  have hnv : c.nv < 2 ^ 64 := by have : 24 * c.nv < 2 ^ 64 := hsz (b := (P.ptP, 24 * c.nv)) (by simp [StepPtrs.blocks]); omega
  have hn : 24 * c.n < 2 ^ 64 := hsz (b := (P.suP, 24 * c.n)) (by simp [StepPtrs.blocks])
  have hP : 24 * 2 ^ c.P < 2 ^ 64 := hsz (b := (P.pkP, 24 * 2 ^ c.P)) (by simp [StepPtrs.blocks])
  have hsb : 48 * c.mv.sb.2 < 2 ^ 64 := hsz (b := pairBlock c.mv.sb) (by simp [StepPtrs.blocks, Prove.OpenMoved.taken])
  have f80 : FW c s1.data 80 P.ptP.toNat := fr (o' := 352) (by simp [toL1]) p2 (BitVec.isLt _)
  have f368 : FW c s1.data 368 c.nv := fr (o' := 344) (by simp [toL1]) p1 hnv
  have f120 : FW c s1.data 120 c.nv := fr (o' := 360) (by simp [toL1]) p3 hnv
  have e0 : SplitW c s1.data 64 168 ((x.rows 1).getD 0 0) := ⟨rd (o' := 0) (v := (lE ((x.rows 1).getD 0 0)).c0) (by simp [toL1]) a0, rd (o' := 8) (v := (lE ((x.rows 1).getD 0 0)).c1) (by simp [toL1]) a1, rd (o' := 16) (v := (lE ((x.rows 1).getD 0 0)).c2) (by simp [toL1]) a2⟩
  have e1 : SplitW c s1.data 240 568 ((x.rows 1).getD 1 0) := ⟨rd (o' := 24) (v := (lE ((x.rows 1).getD 1 0)).c0) (by simp [toL1]) b0, rd (o' := 32) (v := (lE ((x.rows 1).getD 1 0)).c1) (by simp [toL1]) b1, rd (o' := 40) (v := (lE ((x.rows 1).getD 1 0)).c2) (by simp [toL1]) b2⟩
  -- The row is freed.
  obtain ⟨g1, g2⟩ := A1.got he (f := "free") (by decide)
  refine A1.go hp he [(gotAddr "free", 8)] [1] (fun _ ↦ 0) (Host.addrOf (k + 1857)).toBitVec (dead := []) l0Run ⟨rfl, trivial⟩ ⟨g1, trivial⟩ (ap_ro (by simp)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "free" rfl rfl, trivial⟩ trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun s2 W2 _ ↦ ?_, trivial⟩
  have A2 := W2.call he A1 (ours0 rfl) rfl rfl
  have Y2 : Stay c (P.blocks c 1) [(0, 16)] s1.data.dmem s2.data.dmem := stay_of he A1.run W2.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  have hdi : reg s2.data .rdi = P.rwP := (W2.regs (.rdi, .reg .rdi) (by simp [toL0])).trans ((W1.regs (.rdi, .reg .rdi) (by simp [toL1])).trans H.rdi)
  refine AtCall.freeAt (l1 := [(P.inP, 98304), (P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), (P.ptP, 24 * c.nv)]) (b := (P.rwP, 96 * 1)) (l2 := c.mv.taken) L he (h0.trans (W1.reach.trans W2.reach)) A2 hdi fun s3 σ3 A3 _ Y3 r3 ↦ ?_
  -- `eq` is freed.
  obtain ⟨u1, u2⟩ := A3.run.eaWord he
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, v1, v2, -⟩ := he.pre
  have hcl : ∀ q, InRange c.ea 24 q → ClB c q := fun q hq ↦ ⟨(c.ea, 24), by simp, hq⟩
  have hea : Reg1 c.dc s3.data (c.ea, 24) := A3.run.clb_reg he (by decide) (he.rsOk (c.ea, 24) (by simp [OCall.objs])).1 hcl
  have v1' : WordAt s3.data.dmem (c.ea + BitVec.ofNat 64 0) 8 c.mv.eb.2 := by
    rw [show c.ea + BitVec.ofNat 64 0 = c.ea from BitVec.add_zero _]
    exact v1.of_agree fun i hi ↦ A3.run.claim_get he (hcl _ (inRange_of_lt _ (by omega)))
  have v2' : WordAt s3.data.dmem (c.ea + BitVec.ofNat 64 8) 8 c.mv.eb.1.toNat := v2.of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact A3.run.claim_get he (hcl _ (inRange_of_lt _ (by omega)))
  have hpos : ∀ b ∈ c.mv.taken, 0 < b.2 := he.takenPos
  have hebP : 0 < c.mv.eb.2 := by have := hpos (vecBlock c.mv.eb) (by simp [Prove.OpenMoved.taken]); simp only [vecBlock] at this; omega
  have hsbP : 0 < c.mv.sb.2 := by have := hpos (pairBlock c.mv.sb) (by simp [Prove.OpenMoved.taken]); simp only [pairBlock] at this; omega
  have hebS : 24 * c.mv.eb.2 < 2 ^ 64 := hsz (b := vecBlock c.mv.eb) (by simp [StepPtrs.blocks, Prove.OpenMoved.taken])
  obtain ⟨g1, g2⟩ := A3.got he (f := "free") (by decide)
  set env := VEnv s3.data c.dc [(gotAddr "free", 8), (c.argP + 8#64, 8), (c.ea, 24)] [1, 2, 3] (fun _ ↦ 0) (Host.addrOf (k + 1868)).toBitVec with henv
  have l2e : (Sym.load 2 0 8).eval env = c.ea := (ProverX64V3Clmul.Trace.eval_load (r := 2) (off := 0) (by
    rw [Env.base_eq (b := c.argP + 8#64) (n := 8) rfl, show c.argP + 8#64 + BitVec.ofNat 64 0 = c.argP + 8#64 from BitVec.add_zero _]; exact u2)).trans (by simp)
  have l3c : (Sym.load 3 0 8).eval env = BitVec.ofNat 64 c.mv.eb.2 := ProverX64V3Clmul.Trace.eval_load (r := 3) (off := 0) (by rw [Env.base_eq (b := c.ea) (n := 24) rfl]; exact v1')
  have l3p : (Sym.load 3 8 8).eval env = c.mv.eb.1 := (ProverX64V3Clmul.Trace.eval_load (r := 3) (off := 8) (by rw [Env.base_eq (b := c.ea) (n := 24) rfl]; exact v2')).trans (by simp)
  refine A3.go hp he [(gotAddr "free", 8), (c.argP + 8#64, 8), (c.ea, 24)] [1, 2, 3] (fun _ ↦ 0) (Host.addrOf (k + 1868)).toBitVec (dead := []) l2Run ⟨rfl, rfl, rfl, trivial⟩ ⟨g1, u1, hea, trivial⟩ (ap_ro (by simp; omega)) trivial ⟨by exact g2, trivial⟩ trivial
    ⟨got_al (r := 1) (n := 8) "free" rfl rfl, ?_, ?_, trivial⟩ trivial ⟨trivial, rfl, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩ ⟨fun s4 W4 _ ↦ ?_, fun s4 W4 _ ↦ ?_, trivial⟩
  · show c.l + BitVec.ofInt 64 904 = env.base 2 + BitVec.ofInt 64 0
    rw [Env.base_eq (b := c.argP + 8#64) (n := 8) rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, show BitVec.ofInt 64 904 = 904#64 from rfl]
    unfold OCall.l OCall.of OCall.argP
    bv_omega
  · show (Sym.load 2 0 8).eval env = env.base 3 + BitVec.ofInt 64 0
    rw [l2e, Env.base_eq (b := c.ea) (n := 24) rfl]
    exact (BitVec.add_zero _).symm
  · have h : decide ((Sym.load 3 0 8).eval env = BitVec.ofNat 64 0) = true := W4.conds (eaC, true) (by simp [toCd])
    rw [l3c, decNat (by omega) (by decide), decide_eq_true_eq] at h
    omega
  have A4 := W4.call he A3 (ours0 rfl) rfl rfl
  have i3 : ∀ b ∈ [(P.inP, 98304), (P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), (P.ptP, 24 * c.nv)] ++ c.mv.taken, b ∈ P.blocks c 1 := fun b hb ↦ by
    simp only [StepPtrs.blocks, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  have Y13 : Stay c ([(P.inP, 98304), (P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), (P.ptP, 24 * c.nv)] ++ c.mv.taken) [(0, 16)] s1.data.dmem s3.data.dmem := (Y2.mono i3 fun _ h ↦ h).trans Y3
  have W3 := H.words.rest (((Y1.mono i3 fun _ h ↦ h).trans (Y13.mono (fun _ h ↦ h) (by decide)))) (by decide)
  have ld : ∀ {o : Nat} {v : Nat}, FW c s3.data o v → (Sym.load 0 (o + 16) 8).eval env = BitVec.ofNat 64 v := fun {o v} h ↦ ev_loadV (by rw [FW, of_eq] at h; exact h)
  have q4 : reg s4.data .rbx = c.mv.sb.1 ∧ reg s4.data .rbp = BitVec.ofNat 64 (2 ^ c.P) ∧ reg s4.data .r12 = BitVec.ofNat 64 c.mv.sb.2 ∧ reg s4.data .r13 = BitVec.ofNat 64 c.n ∧ reg s4.data .r14 = P.suP ∧ reg s4.data .r15 = P.pkP :=
    ⟨(W4.regs (.rbx, .load 0 600 8) (by simp [toL2])).trans ((ld (o := 584) W3.2.2.2.2.1.2).trans (by simp)), (W4.regs (.rbp, .load 0 696 8) (by simp [toL2])).trans (ld (o := 680) W3.2.2.2.2.2.1.1),
      (W4.regs (.r12, .load 0 592 8) (by simp [toL2])).trans (ld (o := 576) W3.2.2.2.2.1.1), (W4.regs (.r13, .load 0 728 8) (by simp [toL2])).trans (ld (o := 712) W3.2.2.2.2.2.2.1),
      (W4.regs (.r14, .load 0 736 8) (by simp [toL2])).trans ((ld (o := 720) W3.2.2.2.2.2.2.2).trans (by simp)), (W4.regs (.r15, .load 0 704 8) (by simp [toL2])).trans ((ld (o := 688) W3.2.2.2.2.2.1.2).trans (by simp))⟩
  have Y4 : Stay c ([(P.inP, 98304), (P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), (P.ptP, 24 * c.nv)] ++ c.mv.taken) [(0, 16)] s3.data.dmem s4.data.dmem := stay_of he A3.run W4.lst (fun _ h ↦ h) (fun _ h ↦ h) fun _ _ _ _ ↦ ⟨id, heap0 rfl⟩
  refine AtCall.freeAt (l1 := [(P.inP, 98304), (P.suP, 24 * c.n), (P.pkP, 24 * 2 ^ c.P), (P.ptP, 24 * c.nv)]) (b := vecBlock c.mv.eb) (l2 := [pairBlock c.mv.sb, vecBlock c.mv.cb, vecBlock c.mv.bb]) L he (r3.trans W4.reach) A4
    ((W4.regs (.rdi, .load 3 8 8) (by simp [toL2])).trans l3p) fun s5 σ5 A5 K5 Y5 r5 ↦ ?_
  -- The packs' table, the inputs' sums and the instance's.
  have nz : ∀ {n : Nat}, 0 < n → n < 2 ^ 64 → BitVec.ofNat 64 n ≠ 0 := fun {n} h h' e ↦ by have := congrArg BitVec.toNat e; rw [nat64 h'] at this; exact absurd this (by show n ≠ 0; omega)
  refine AtL.free (l1 := [(P.inP, 98304), (P.suP, 24 * c.n)]) (b := (P.pkP, 24 * 2 ^ c.P)) (l2 := [(P.ptP, 24 * c.nv), pairBlock c.mv.sb, vecBlock c.mv.cb, vecBlock c.mv.bb]) L hp he r5 A5 l3Run
    (by rw [K5 .rbp rfl, q4.2.1]; exact nz (Nat.two_pow_pos _) (by omega)) ((K5 .r15 rfl).trans q4.2.2.2.2.2) (by decide) fun s6 σ6 A6 K6 Y6 r6 ↦ ?_
  refine AtL.free (l1 := [(P.inP, 98304)]) (b := (P.suP, 24 * c.n)) (l2 := [(P.ptP, 24 * c.nv), pairBlock c.mv.sb, vecBlock c.mv.cb, vecBlock c.mv.bb]) L hp he r6 A6 l4Run
    (by rw [K6 .r13 (by simp), K5 .r13 rfl, q4.2.2.2.1]; exact nz (Nat.two_pow_pos _) (by omega)) ((K6 .r14 (by simp)).trans ((K5 .r14 rfl).trans q4.2.2.2.2.1)) (by decide) fun s7 σ7 A7 K7 Y7 r7 ↦ ?_
  refine AtL.free (l1 := [(P.inP, 98304), (P.ptP, 24 * c.nv)]) (b := pairBlock c.mv.sb) (l2 := [vecBlock c.mv.cb, vecBlock c.mv.bb]) L hp he r7 A7 l5Run
    (by rw [K7 .r12 (by simp), K6 .r12 (by simp), K5 .r12 rfl, q4.2.2.1]; exact nz hsbP (by omega)) ((K7 .rbx (by simp)).trans ((K6 .rbx (by simp)).trans ((K5 .rbx rfl).trans q4.1))) (by decide) fun s8 σ8 A8 K8 Y8 r8 ↦ ?_
  have i8 : ∀ {l : List Region}, (P.inP, 98304) ∈ l → (P.ptP, 24 * c.nv) ∈ l → ∀ b ∈ [(P.inP, 98304), (P.ptP, 24 * c.nv)], b ∈ l := fun h1 h2 b hb ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h1
    · exact h2
  have Y18 : Stay c [(P.inP, 98304), (P.ptP, 24 * c.nv)] [(0, 16)] s1.data.dmem s8.data.dmem :=
    ((Y13.trans Y4).mono (i8 (by simp) (by simp)) fun _ h ↦ h).trans ((Y5.mono (i8 (by simp) (by simp)) fun _ h ↦ h).trans ((Y6.mono (i8 (by simp) (by simp)) fun _ h ↦ h).trans ((Y7.mono (i8 (by simp) (by simp)) fun _ h ↦ h).trans (Y8.mono (i8 (by simp) (by simp)) fun _ h ↦ h))))
  have Y08 := (Y1.mono (bl' := [(P.inP, 98304), (P.ptP, 24 * c.nv)]) (i8 (by simp [StepPtrs.blocks]) (by simp [StepPtrs.blocks])) fun _ h ↦ h).trans (Y18.mono (fun _ h ↦ h) (by decide))
  have t8 : ∀ {l : List Region}, vecBlock c.mv.cb ∈ l → vecBlock c.mv.bb ∈ l → ∀ b ∈ c.tabs, b ∈ l := fun h1 h2 b hb ↦ by
    simp only [OCall.tabs, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact h1
    · exact h2
  have Y0t : Stay c c.tabs lastR st.data.dmem s8.data.dmem := (Y1.mono tabs_blocks fun _ h ↦ h).trans (((Y13.trans Y4).mono (t8 (by simp [Prove.OpenMoved.taken]) (by simp [Prove.OpenMoved.taken])) (by decide)).trans
    ((Y5.mono (t8 (by simp) (by simp)) (by decide)).trans ((Y6.mono (t8 (by simp) (by simp)) (by decide)).trans ((Y7.mono (t8 (by simp) (by simp)) (by decide)).trans (Y8.mono (t8 (by simp) (by simp)) (by decide))))))
  have W8 := H.words.rest Y08 (by decide)
  have hrl : x.rs.length = c.nv := ProverAsm.Model.KeccakGkr.Stage.openSteps_length H.drive
  have hz : c.inputsT.toList.length = 4096 := by
    rw [Array.length_toList]
    exact (ProverAsm.Model.KeccakGkr.size_slotWeights ..).trans (by rw [show c.shape.slotLog = 6 from ProverAsm.Model.KeccakGkr.slotLog_shapeOf c.P]; norm_num)
  refine cont s8 σ8 ?_ A8.pc r8
  exact
    { body := A8.body
      wordsA := W8.1
      wordsB := W8.2.1
      wordsC := W8.2.2.1
      wordsD := W8.2.2.2.1
      point := ⟨Y18.fw rfl f368, Y18.fw rfl f80, Y18.fw rfl f120, Y08.blk (b := (P.ptP, 24 * c.nv)) (by simp) (by rw [hrl]) H.pointAt⟩
      onInputs := ⟨Y18.fw rfl e0.1, Y18.fw rfl e0.2.1, Y18.fw rfl e0.2.2⟩
      onInstance := ⟨Y18.fw rfl e1.1, Y18.fw rfl e1.2.1, Y18.fw rfl e1.2.2⟩
      held := Y0t.held (fun _ h ↦ h) H.held
      inputs := Y08.blk (b := (P.inP, 98304)) (by simp) (by rw [hz]) H.inputs
      drive := H.drive }

end

end

#guard_axioms LastRow.finish

end ProverX64V3Clmul.KeccakGkr.OpenFn
