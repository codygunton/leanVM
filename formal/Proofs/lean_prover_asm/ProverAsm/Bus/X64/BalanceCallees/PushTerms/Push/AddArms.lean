module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Calls

/-!
# `leaf::push_terms`: the arms that call `add_term`

`call_add`: an arm's call of `add_term` on the term the arm wrote to its frame (48 bytes at RSP + 8, `frB + 16`),
through `add_term`'s contract (`AddTermSpec`, `Sg + 32` bytes of stack), to `done` with the model's `addTerm`.
`term_usize`, `term_coef`: the term's words, from the leaf's writes (`TermW`). Then each arm: `Col`, `Scaled`,
`Prod`, `Index`, `Public`.
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms addTerm)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Statement.TranscriptTier (NotOwned)
open ProverX64V3Clmul.Bus.LeafPushTerms (jumpTargets)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm (ww_of_call limbW eBytes_of AddTermSpec AddTermPre)
open ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push (add64)
open ProverAsm.Bus.X64.Coarsen (df_leaf usize_leaf)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- The arms that call `add_term`. -/
def callArms : List Cut2 := [aCol, aScaled, aProd, aIndex, aPub]

omit [Host] in
theorem addr3 (a : BitVec 64) (l j : Nat) :
    off (a + BitVec.ofNat 64 16) 24 + BitVec.ofNat 64 (8 * l + j) = a + BitVec.ofNat 64 (40 + 8 * l) + BitVec.ofNat 64 j := by
  rw [off, addr_add, addr_add, addr_add, show 16 + (24 + (8 * l + j)) = 40 + 8 * l + j by omega]

/-- **The term's coefficient**, from the leaf's writes to the frame. -/
theorem term_coef {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {b : BitVec 64}
    (hb0 : env.regions[0]? = some (b, 120)) {f : Nat → Sym}
    (hf : ∀ l < 3, ∀ t < 8, findWrite 0 (40 + 8 * l + t) Sy.mem = some (f l, t)) {x : E}
    (hx : ∀ l < 3, (f l).eval env = limbW x l) : BytesAt d.dmem (off (b + BitVec.ofNat 64 16) 24) x.toBytes :=
  eBytes_of fun l hl j hj => by
    have := ProverAsm.Bus.X64.word_at hm hb0 (off := 40 + 8 * l) (by omega) (hf l hl) j hj
    rw [addr3, this, hx l hl]

theorem lit_toNat {env : Env} {n : Nat} (hn : n < 2 ^ 64) : ((Sym.lit n).eval env).toNat = n := by
  show (BitVec.ofNat 64 n).toNat = n
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- The term's tag word. -/
theorem tag_at {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {b : BitVec 64}
    (hb0 : env.regions[0]? = some (b, 120)) {n : Nat} (hn : n < 2 ^ 64)
    (hw : ∀ t < 8, findWrite 0 (16 + t) Sy.mem = some (.lit n, t)) : UsizeAt d.dmem (b + BitVec.ofNat 64 16) n := by
  have := usize_leaf hm hb0 (off := 16) (by decide) hw
  rwa [lit_toNat hn] at this

/-- A `usize` field of the term, at offset `o` of its 48 bytes. -/
theorem field_at {env : Env} {Sy : SState} {d : MachineData} (hm : Match env Sy d) {b : BitVec 64}
    (hb0 : env.regions[0]? = some (b, 120)) {o : Nat} (ho : 16 + o + 8 ≤ 120) {v : Sym} {n : Nat}
    (hw : ∀ t < 8, findWrite 0 (16 + o + t) Sy.mem = some (v, t)) (hv : (v.eval env).toNat = n) :
    UsizeAt d.dmem (off (b + BitVec.ofNat 64 16) o) n := by
  have := usize_leaf hm hb0 (off := 16 + o) ho hw
  rw [hv] at this
  rw [off, addr_add]
  exact this

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- **An arm's call of `add_term`**, the term `t` in the frame at `frB + 16`. -/
theorem call_add (hS : 112 ≤ SS) {Sg : Nat} (hat : AddTermSpec rt (Sg + 32)) (hSg : Sg + 144 ≤ SS) {i : Nat}
    (hAm : arm i (csize c) ∈ callArms) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st)
    {Sy : SState} {st1 : MachineState} (hm : Match ((arm i (csize c)).envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok ((arm i (csize c)).envAt k g st.data) k st1 (.call AddTerm.addTermLabel 145))
    (hok : callOk2 [] [] [] (arm i (csize c)) done 2 Sy frameLim [] [] = true) (hregs : CallRegs Sy)
    {t : Term} (hT : TermAt st1.data.dmem (frB m0 + BitVec.ofNat 64 16) t) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (addTerm ts t, kc) d) g' st2) ∨ AtStop st2) st1 := by
  obtain ⟨hS0, hS1⟩ := h.stack
  obtain ⟨⟨hoV, -⟩, -, -, -, -, -, -, -, hVT, -⟩ := h.reg_parts
  set E := (arm i (csize c)).envAt k g st.data with hE
  have hb0 : E.regions[0]? = some (frB m0, 120) := by rw [hE, arm_regions hA]; rfl
  have hk01 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk01
  have hdf1 : st1.data.df = false := (df_leaf hm).trans hA.p.1
  have hso : SameOutside st.data.dmem st1.data.dmem (scratch m0 SS) :=
    (hm.sameOutside_within hA.wf (ww_of_call hok)).mono fun a ha =>
      inLim_scratch h.rt hS hA rfl (l := frameLim) (by decide) ha
  obtain ⟨-, σ, tp', cap', hσ, hB, hno, hK⟩ := h.acc_frame hA.p hso hk01 hdf1
  have hrsp : rspOf st1.data = frB m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) hregs.1]
    show E.base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hb0]; exact BitVec.add_zero _
  have hrdi : reg st1.data .rdi = reg m0 .rcx := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.var Reg64.rcx.idx) hregs.2.1]
    exact hA.fixed.regs .rcx
  have hrsi : reg st1.data .rsi = frB m0 + BitVec.ofNat 64 16 := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.ptr 0 16) hregs.2.2]
    show E.base 0 + BitVec.ofInt 64 16 = _
    rw [Env.base_eq hb0]; rfl
  have hT0 : (frB m0 + BitVec.ofNat 64 16).toNat = (rspOf m0).toNat - 96 := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]; omega
  have hoT : OffStack st1.data (Sg + 32) (frB m0 + BitVec.ofNat 64 16) 48 := by
    refine ⟨by unfold NoWrap; omega, ?_⟩
    unfold Apart
    rw [hrsp, hT0, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    omega
  have hpre : AddTermPre rt (Sg + 32) σ ts t tp' cap' st1.data := by
    refine ⟨hdf1, callee_rtPre h.rt h.x_off (by omega) hrsp hk1 hσ, by rw [hrdi]; exact hB.1,
      by rw [hrdi]; exact hB.2.1, hB.2.2.1, by rw [hrsi]; exact hT, fun j hj => ?_, ?_⟩
    · have := hA.wf.mapped 0 (frB m0) 120 hb0 (16 + j) (by omega)
      rw [hrsi, addr_add]
      exact hk01 _ this
    · rw [hrdi, hrsi]
      refine ⟨fun r hr => ?_, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact ⟨h.callee_off hS (by omega) hrsp hoV, fun j hj => hno _ ⟨_, List.mem_cons_self,
            ProverAsm.Commit.X64.inRange_add _ hj⟩, (h.regs.1 (reg m0 .rcx, 24) (by simp)).2.2⟩
        · refine ⟨hoT, fun j hj => ?_, fun l hl j hj hin =>
            h.rt.2.2.2.2.2 l hl j hj (h.frame_ret (o := 16) (len := 48) (by omega) (by omega) hS hin)⟩
          show ¬σ.own (frB m0 + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)
          have ht := toNat_add_ofNat (frB m0 + BitVec.ofNat 64 16) j (by omega)
          rw [hT0] at ht
          exact hσ.not_frame h.rt hS h.x_off (by omega) (by omega)
        · exact ⟨h.buf_off hS (by omega) hrsp hσ hB, fun j hj => h.buf_not_own hσ hB hj, h.buf_got hσ hB⟩
      · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
          List.Pairwise.nil, and_true]
        exact ⟨⟨ProverAsm.Commit.X64.Apart.symm (h.frame_apart hoV (o := 16) (len := 48) (by omega) (by omega) hS),
          h.buf_apart hσ hB hoV.1 (by decide) (fun j hj hs => h.src_not_vec hs
            (ProverAsm.Commit.X64.inRange_add _ hj)) hVT⟩,
          h.frame_apart (h.buf_off0 hσ hB) (o := 16) (len := 48) (by omega) (by omega) hS, fun _ h => h.elim⟩
  refine Eventually.mono (At2.callS (Stp := AtStop) (B := done) (H' := fun _ _ => False)
      (P' := fun _ d => Acc rt σ0 m0 tp cap (addTerm ts t, kc) d) hA hm hpc (hat σ ts t tp' cap') hpre rfl
      (σ := []) (res := []) (resM := []) (p := 2) (lim := frameLim) (clim := []) (cp := [])
      (Rc := fun a => σ.own a ∨ scratch st1.data (Sg + 32) a ∨
        (InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a) ∨ (st1.data.dmem.get? a).isNone)
      hok ?_) fun st2 h => h.elim (fun h => .inl ⟨_, h⟩) .inr
  intro st2 hpost
  obtain ⟨σ2, tp2, cap2, hrp, hdf2, hlive, hnoV, hT2, hU2, hl2, hown⟩ := hpost
  simp only [hrdi] at hrp hnoV hT2 hU2
  have hsrc := hB.2.2.2.2.1
  have hR8 : ∀ a, InRange (reg m0 .r8) 24 a → ¬(σ.own a ∨ scratch st1.data (Sg + 32) a ∨
      (InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a) ∨ (st1.data.dmem.get? a).isNone) :=
    fun a ha => h.r8_out hno hk1 hrsp (by omega) hsrc ha
  refine ⟨h.call_eff hA (h.arm_regOk hA) hσ hsrc hk1 hk01 hrsp (by omega) (clim := [])
      (fun a ha => ha.elim .inl fun h => .inr (.inl h)) hrp,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq), (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (List.all_eq_true.mp arm_cov_call _ hAm) h)) fun h => h.elim, ?_⟩
  refine h.acc_after hσ hB hno hk1 hrp (fun a ha => ha.elim .inl fun h => .inr (.inl h)) hlive hnoV
    (fun a ha hg => hR8 a ha (.inr (.inr (.inl hg)))) hT2 hU2 hl2 hown hdf2 fun j hj => ?_
  have hj' : j < 24 := by rw [eBytes_length] at hj; exact hj
  exact (hrp.2.2.2.1 _ (hR8 _ (ProverAsm.Commit.X64.inRange_add _ hj'))).trans (hK j hj)

/-! ## The term's words -/

omit h in
/-- The frame's region at an arm. -/
theorem arm_frame {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) :
    ((arm i (csize c)).envAt k g st.data).regions[0]? = some (frB m0, 120) := by
  rw [arm_regions hA]; rfl

omit h in
/-- The `ofNat` of a `usize`'s value. -/
theorem toNat_usize {d : DataMem} {a : BitVec 64} {v : Nat} (hu : UsizeAt d a v) : (BitVec.ofNat 64 v).toNat = v := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu.1]

/-- **`Col(i)`**: `add_term(terms, (Col(i), w))`. -/
theorem col_step (hp : Placed pcode k) (hS : 112 ≤ SS) {Sg : Nat} (hat : AddTermSpec rt (Sg + 32))
    (hSg : Sg + 144 ≤ SS) {i : Nat} (hc : c = .col i) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (armOf c) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st2) ∨ AtStop st2) st := by
  subst hc
  change AtP k m0 σ0 SS tp cap (arm 127 (csize (.col i))) _ g st at hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wCol ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb0 := arm_frame hA
  have hu := h.coord.2
  have hT : TermAt st1.data.dmem (frB m0 + BitVec.ofNat 64 16) (.col i, w) :=
    ⟨⟨tag_at hm hb0 (by decide) col_w.1,
      field_at hm hb0 (o := 8) (by decide) (col_w.2.1 _ (List.mem_singleton_self _))
        ((congrArg BitVec.toNat (h.arm_usize hS hA (o := 8) (by simp only [csize]; omega) hu)).trans (toNat_usize hu))⟩,
      term_coef hm hb0 col_w.2.2 fun l hl => h.arm_w hS hA hl⟩
  exact h.call_add hS hat hSg (.head _) hA hm hpc col_done col_regs hT

/-- **`Index`**: `add_term(terms, (Index, w))`. -/
theorem index_step (hp : Placed pcode k) (hS : 112 ≤ SS) {Sg : Nat} (hat : AddTermSpec rt (Sg + 32))
    (hSg : Sg + 144 ≤ SS) (hc : c = .index) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (armOf c) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st2) ∨ AtStop st2) st := by
  subst hc
  change AtP k m0 σ0 SS tp cap (arm 52 (csize .index)) _ g st at hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wIndex ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb0 := arm_frame hA
  have hT : TermAt st1.data.dmem (frB m0 + BitVec.ofNat 64 16) (.index, w) :=
    ⟨tag_at hm hb0 (by decide) index_w.1,
      term_coef hm hb0 index_w.2.2 fun l hl => h.arm_w hS hA hl⟩
  exact h.call_add hS hat hSg (.tail _ (.tail _ (.tail _ (.head _)))) hA hm hpc index_done index_regs hT

/-- **`Public(s)`**: `add_term(terms, (Col(public + s), w))`. -/
theorem pub_step (hp : Placed pcode k) (hS : 112 ≤ SS) {Sg : Nat} (hat : AddTermSpec rt (Sg + 32))
    (hSg : Sg + 144 ≤ SS) {s : Nat} (hc : c = .publicCol s) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (armOf c) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st2) ∨ AtStop st2) st := by
  subst hc
  change AtP k m0 σ0 SS tp cap (arm 132 (csize (.publicCol s))) _ g st at hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wPub ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb0 := arm_frame hA
  have hu := h.coord.2
  have hbd : pub + s < 2 ^ 64 := h.pubs s (by simp [Coord.publics])
  have hv : ((Sym.bin .add .W64 (.load 4 8 8) (.var Reg64.rdx.idx)).eval
      ((arm 132 (csize (.publicCol s))).envAt k g st.data)).toNat = pub + s := by
    show (BinOp.apply .add .W64 (((arm 132 (csize (.publicCol s))).envAt k g st.data).load 4 8 8)
      (g Reg64.rdx.idx)).toNat = _
    rw [add64, h.arm_usize hS hA (o := 8) (by simp only [csize]; omega) hu,
      hA.fixed.regs .rdx, BitVec.toNat_add, toNat_usize hu, show m0.regs.get64 .rdx = reg m0 .rdx from rfl,
      h.hpub, Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  have hT : TermAt st1.data.dmem (frB m0 + BitVec.ofNat 64 16) (.col (pub + s), w) :=
    ⟨⟨tag_at hm hb0 (by decide) pub_w.1,
      field_at hm hb0 (o := 8) (by decide) (pub_w.2.1 _ (List.mem_singleton_self _)) hv⟩,
      term_coef hm hb0 pub_w.2.2 fun l hl => h.arm_w hS hA hl⟩
  exact h.call_add hS hat hSg (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))) hA hm hpc pub_done pub_regs hT

/-- `w · k`'s limbs, as the arms compute them from `w`'s limbs and `k` at offset `o` of the coordinate. -/
theorem mul_limbs (hS : 112 ≤ SS) {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) {o : Nat} {x : K}
    (ho : o + 8 ≤ csize c) (hx : BytesAt m0.dmem (off (reg m0 .rdi) o) x.toBytes) {l : Nat} (hl : l < 3) :
    ((if l = 2 then limbS (wl 2) (.load 4 o 8) else limbV (wl 0) (wl 1) (.load 4 o 8) l (wl l)).eval
      ((arm i (csize c)).envAt k g st.data)) = limbW (w * ofK x) l := by
  rw [limbW_mul w x hl, ← h.arm_w hS hA hl, ← h.arm_k hS hA ho hx]
  match l, hl with
  | 0, _ => exact eval_limbV (j := 0) (by decide) rfl
  | 1, _ => exact eval_limbV (j := 1) (by decide) rfl
  | 2, _ => exact eval_limbS

/-- **`Scaled(i, k)`**: `add_term(terms, (Col(i), w · k))`. -/
theorem scaled_step (hp : Placed pcode k) (hS : 112 ≤ SS) {Sg : Nat} (hat : AddTermSpec rt (Sg + 32))
    (hSg : Sg + 144 ≤ SS) {i : Nat} {x : K} (hc : c = .scaled i x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (armOf c) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st2) ∨ AtStop st2) st := by
  subst hc
  change AtP k m0 σ0 SS tp cap (arm 55 (csize (.scaled i x))) _ g st at hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wScaled ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb0 := arm_frame hA
  obtain ⟨-, hu, hx⟩ := h.coord
  have hT : TermAt st1.data.dmem (frB m0 + BitVec.ofNat 64 16) (.col i, w * ofK x) :=
    ⟨⟨tag_at hm hb0 (by decide) scaled_w.1,
      field_at hm hb0 (o := 8) (by decide) (scaled_w.2.1 _ (List.mem_singleton_self _))
        ((congrArg BitVec.toNat (h.arm_usize hS hA (o := 8) (by simp only [csize]; omega) hu)).trans (toNat_usize hu))⟩,
      term_coef hm hb0 scaled_w.2.2 fun l hl => h.mul_limbs hS hA (o := 16) (by simp only [csize]; omega) hx hl⟩
  exact h.call_add hS hat hSg (.tail _ (.head _)) hA hm hpc scaled_done scaled_regs hT

/-- **`Prod(i, j, k)`**: `add_term(terms, (Prod(i, j), w · k))`. -/
theorem prod_step (hp : Placed pcode k) (hS : 112 ≤ SS) {Sg : Nat} (hat : AddTermSpec rt (Sg + 32))
    (hSg : Sg + 144 ≤ SS) {i j : Nat} {x : K} (hc : c = .prod i j x) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP k m0 σ0 SS tp cap (armOf c) (fun _ d => Acc rt σ0 m0 tp cap (ts, kc) d) g st) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', AtP k m0 σ0 SS tp cap done
      (fun _ d => Acc rt σ0 m0 tp cap (pushTerms pub w c (ts, kc)) d) g' st2) ∨ AtStop st2) st := by
  subst hc
  change AtP k m0 σ0 SS tp cap (arm 91 (csize (.prod i j x))) _ g st at hA
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTargets) wProd ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hb0 := arm_frame hA
  obtain ⟨-, hu, hv, hx⟩ := h.coord
  have hT : TermAt st1.data.dmem (frB m0 + BitVec.ofNat 64 16) (.prod i j, w * ofK x) :=
    ⟨⟨tag_at hm hb0 (by decide) prod_w.1,
      field_at hm hb0 (o := 8) (by decide) (prod_w.2.1 _ (List.mem_cons_self))
        ((congrArg BitVec.toNat (h.arm_usize hS hA (o := 8) (by simp only [csize]; omega) hu)).trans (toNat_usize hu)),
      field_at hm hb0 (o := 16) (by decide) (prod_w.2.1 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
        ((congrArg BitVec.toNat (h.arm_usize hS hA (o := 16) (by simp only [csize]; omega) hv)).trans (toNat_usize hv))⟩,
      term_coef hm hb0 prod_w.2.2 fun l hl => h.mul_limbs hS hA (o := 24) (by simp only [csize]; omega) hx hl⟩
  exact h.call_add hS hat hSg (.tail _ (.tail _ (.head _))) hA hm hpc prod_done prod_regs hT

end Facts

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
