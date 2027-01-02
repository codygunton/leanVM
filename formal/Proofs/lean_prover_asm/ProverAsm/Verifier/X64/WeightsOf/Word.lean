module

public import ProverAsm.Verifier.X64.WeightsOf.Zero
import ProverAsm.Bus.X64.Sret.Prod
import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Bus.X64.TableInputs.Scaled.Load

/-!
# `verifier::keccak::weights_of`: a word

`hd_step`: the call of the window function. `ac_step`, `rv_step`: no window, or the limbs reversed. `nx_step`: the next word, or the return.
-/

namespace ProverAsm.Verifier.X64.WeightsOf

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Bus.X64.Sret
open ProverAsm.Bus.X64
open ProverX64V3Clmul.Verifier.KeccakWeightsOf (code)
open ProverAsm.Bus.X64.BalanceCallees.FoldHalves (add64 sub64 mul64)
open ProverAsm.Bus.X64.LayoutTables (zero_test)
open ProverAsm.Bus.X64.TableInputs.Scaled (ww_edge ww_exit)
open ProverAsm.Bus.X64.LayoutTables.Clmul (revL eval_revL)
open ProverAsm.Model.KeccakGkr.Stage (weightsOf)

set_option Elab.async false

public section

variable [Host] {k : Nat} {rt : Runtime} {S Sc Sf : Nat} {σ0 σ : RtState} {T : BitVec 64} {f : Label} {wins : Nat → List Window} {N : Nat} {words : List E} {len : Nat}
  {m0 d : MachineData} {g g' : Nat → BitVec 64} {st st' : MachineState} {A B : Cut2} {P P' : (Nat → BitVec 64) → DataMem → Prop} {Sy : SState} {σs : List (Nat × Sym)}
  {lim : List (Nat × Nat × Nat)} {wp : BitVec 64} {w i : Nat} {env : Env}

theorem gk {l : List Nat} (h : keepsL σs l = true) {j : Nat} (hj : j ∈ l := by decide) : gOf σs env j = env.vars j := by
  have := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp h j hj)
  simp [gOf, sv, this, Sym.eval]

omit [Host] in
theorem Cm.ghost (h : Cm words wp w g) (e : ∀ j ∈ wordL, g' j = g j) : Cm words wp w g' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨h1, (e 35 (by decide)).trans h2, (e 40 (by decide)).trans h3, (e 36 (by decide)).trans h4⟩

omit [Host] in
theorem Lw.ghost (h : Lw words w g) (e : ∀ j ∈ wordL, g' j = g j) : Lw words w g' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨(e 30 (by decide)).trans h1, (e 31 (by decide)).trans h2, (e 34 (by decide)).trans h3⟩

omit [Host] in
theorem Mw.ghost (h : Mw wins words T wp w g) (e : ∀ j ∈ winL, g' j = g j) : Mw wins words T wp w g' := by
  have e' : ∀ j ∈ wordL, g' j = g j := fun j hj ↦ e j (List.mem_append_left _ hj)
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.ghost e', h2.ghost e', (e 45 (by decide)).trans h3, (e 50 (by decide)).trans h4, (e 51 (by decide)).trans h5, (e 52 (by decide)).trans h6, (e 55 (by decide)).trans h7⟩

theorem ghosts {l : List Nat} (h : keepsL σs l = true) : ∀ j ∈ l, gOf σs (A.envAt k g st.data) j = g j := fun _ hj ↦ gk h hj

/-- **The cut of a flat state.** -/
theorem tgtF (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (h1 : B.rs = rs0 ++ []) (h2 : B.ro = roL ++ []) (h3 : B.born = []) (h4 : B.bounds = alignW)
    (h5 : B.aliases = []) (hb : Bases g) (h17 : g 17 = base fsz m0) (h : P g d.dmem) : Tgt k S 24 σ0 m0 B g (blk len g) P d :=
  tgt_of C h1 h2 h3 h4 hb h17 I.aligned (fun _ h ↦ nomatch h) (fun _ _ h ↦ by simp at h) (fun q h ↦ by rw [h5] at h; cases h) h

/-- **The cut of a window.** -/
theorem tgtW (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0) (h1 : B.rs = rs0 ++ [(42, 32)]) (h2 : B.ro = roL ++ [13]) (h3 : B.born = [])
    (h4 : B.bounds = alignW) (h5 : B.aliases = []) (hb : Bases g) (h17 : g 17 = base fsz m0) (hw : w < words.length) (hi : i < (wins w).length) (h42 : g 42 = off T (64 * w + 32 * i))
    (h : P g d.dmem) : Tgt k S 24 σ0 m0 B g (blk len g) P d := by
  have hN := I.count.2.2
  have h2w := (I.table.1.2 w (by omega)).1
  refine tgt_of C h1 h2 h3 h4 hb h17 I.aligned (fun _ h ↦ nomatch h) (fun j q hq ↦ ?_) (fun q h ↦ by rw [h5] at h; cases h) h
  match j, hq with
  | 0, hq =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hq
    subst hq
    simp only [h42]
    exact ⟨by decide, noWrap_sub I.table.1.1 (by decide) (by omega), .inl ⟨by simp, by simp, fun t ht ↦ by
      rw [show off T (64 * w + 32 * i) + BitVec.ofNat 64 t = T + BitVec.ofNat 64 (64 * w + 32 * i + t) from add_ofNat _ _ _]; exact rd_win C (by omega)⟩⟩

omit [Host] in
theorem ckW : edgeCk fsz 24 ac nx dirt = true ∧ edgeCk fsz 24 ac rv dirt = true ∧ edgeCk fsz 24 nx hd [] = true ∧ edgeCk fsz 24 rv wh dirt = true ∧
    edgeCk fsz 24 wh nx dirt = true ∧ edgeCk fsz 24 wh wh dirt = true ∧ edgeCk fsz 24 wh bh dirt = true ∧ edgeCk fsz 24 bh mt dirt = true ∧ edgeCk fsz 24 mt WeightsOf.rt dirt = true ∧
    edgeCk fsz 24 WeightsOf.rt md dirt = true ∧ edgeCk fsz 24 md sb dirt = true ∧ edgeCk fsz 24 sb rd dirt = true ∧ edgeCk fsz 24 rd bh [(14, 0, 24), (0, 0, 624)] = true ∧
    edgeCk fsz 24 rd nx [(14, 0, 24), (0, 0, 624)] = true ∧ edgeCk fsz 24 rd wh [(14, 0, 24), (0, 0, 624)] = true := by decide +kernel

omit [Host] in
theorem lmW : limsOk fsz 24 ac dirt = true ∧ limsOk fsz 24 nx [] = true ∧ limsOk fsz 24 nx [(1, 0, 24)] = true ∧ limsOk fsz 24 rv dirt = true ∧ limsOk fsz 24 wh dirt = true ∧
    limsOk fsz 24 bh dirt = true ∧ limsOk fsz 24 mt dirt = true ∧ limsOk fsz 24 WeightsOf.rt dirt = true ∧ limsOk fsz 24 md dirt = true ∧ limsOk fsz 24 sb dirt = true ∧
    limsOk fsz 24 rd [(14, 0, 24), (0, 0, 624)] = true := by decide +kernel

omit [Host] in
theorem accN_size : (accN wins words len w i).size = len := by rw [← accB_zero, accB_size]

/-- **A buffer across a leaf that writes the frame only.** -/
theorem arr_leaf (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (hA : AtS k rt S fsz 24 σ0 m0 A (blk len) P g st) (hl : limsOk fsz 24 A lim = true) (hbo : A.born = [])
    (hw : writesWithin Sy lim = true) (hm : Match (A.envAt k g st.data) Sy st'.data) {a : Array E} (hsz : a.size = len) (h : Arr a g st.data.dmem) (e : g' 29 = g 29) :
    Arr a g' st'.data.dmem :=
  (h.congr fun i hi ↦ blk_same C hA hl (.inl hbo) hw hm (by rwa [hsz] at hi)).ghost e

/-- **What a call of the window function did.** -/
theorem eff_win {m1 d2 : MachineData} (h : RtPre rt Sf σ m1) (hq : WindowFnPost Sf T wins w m1 d2) : Eff rt Sf σ σ [] m1 d2 := by
  obtain ⟨-, -, hs, hdf, hk, ho⟩ := hq
  obtain ⟨hst, hinv, hla, how, hgot, hgo⟩ := id h
  have hsc : ∀ {a}, scratch m1 Sf a → (m1.dmem.get? a).isSome := fun ha ↦ ProverX64V3Clmul.KeccakGkr.stackOk_mapped hst (scratchRet_of_scratch ha)
  have hf := (ProverX64V3Clmul.KeccakGkr.Frame.refl (W := fun _ ↦ False) (G := fun _ ↦ False) h).ext hk ho (fun p hp ho ↦ how p (scratchRet_of_scratch hp) ho)
    fun l hl i hi hp ↦ hgo l hl i hi (scratchRet_of_scratch hp)
  exact ⟨hf.mono (fun _ h ↦ h.elim False.elim id) fun _ h ↦ h, hs, hdf, HoleKept.of_sameOutside ho fun _ ↦ hsc, rfl, fun _ h ↦ nomatch h⟩

/-- **The call of the window function.** -/
theorem hd_step (hp : Placed code k) (hfn : WindowFnSpec Sf T wins N f) (hSf : Sf + fsz ≤ S) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 hd (blk len) (PO wins words len (reg m0 .rdx) w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 ac (blk len) (PA wins words len T (reg m0 .rdx) w) g' st') st := by
  have hb := bases hA (rs := [(40, 24)]) rfl rfl
  obtain ⟨σ, H, -, hc, ha⟩ := id hA.p
  obtain ⟨hw, h35, h40, h36⟩ := id hc
  have hN := I.count.2.2
  have hl := word_load (env := hd.envAt k g st.data) C I H rfl hw (Env.base_eq (b := g 40) (n := 24) rfl |>.trans h40)
  have g4 : g 4 = addrOf f := (hA.fixed.regs .rsi).trans I.fn
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wHd ⟨rfl, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hpc' : Stop.Ok (hd.envAt k g st.data) k st' (.call f ac.i) := by
    refine ⟨hpc.1.trans ?_, hpc.2⟩
    show Int64.ofBitVec (g 4) = _
    rw [g4]
    rfl
  have hrdi : reg st'.data .rdi = BitVec.ofNat 64 w := by
    rw [show reg st'.data .rdi = _ from hm.regs .rdi (.var 35) rdiHd]
    exact h35
  refine (AtS.call (Stp := fun _ ↦ False) (Pre := fun σ m ↦ RtPre rt Sf σ m ∧ WindowFnPre Sf T wins N w m) (Post := fun σ m m' ↦ RtPre rt Sf σ m ∧ WindowFnPost Sf T wins w m m')
    (bl' := blk len) (P' := PA wins words len T (reg m0 .rdx) w) C hA hm hpc'
    (fun σ m hp ↦ (hfn w (by omega) m hp.2).mono fun _ h ↦ .inl ⟨h.1, h.2.1, hp.1, h.2.2⟩) okHd ckHd hSf
    (fun σ H1 hrt _ _ hsp ↦ ⟨hrt, hrt.1, H1.df, hrdi, ?_, fun i hi ↦ ⟨?_, fun h ↦ ?_⟩⟩) fun σ d2 _ H1 _ hP hq ↦ ⟨σ, [], eff_win hq.1 hq.2, fun H2 hsame ↦ ?_⟩).mono
      fun _ h ↦ h.elim id False.elim
  · refine ⟨I.table.1.1, fun v hv ↦ ?_⟩
    obtain ⟨t1, t2, t3⟩ := I.table.1.2 v hv
    have hu : ∀ {o n : Nat}, o + 8 ≤ 72 * N → UsizeAt m0.dmem (off T o) n → UsizeAt st'.data.dmem (off T o) n := fun ho h ↦ H1.usize h fun t ht ↦ by
      rw [show off T _ + BitVec.ofNat 64 t = T + BitVec.ofNat 64 (_ + t) from add_ofNat _ _ _]
      exact rd_win C (by omega)
    exact ⟨t1, hu (by omega) t2, fun i hi ↦ ⟨hu (by omega) (t3 i hi).1, hu (by omega) (t3 i hi).2.1, hu (by omega) (t3 i hi).2.2.1, hu (by omega) (t3 i hi).2.2.2⟩⟩
  · exact H1.kept (rd_win C hi).not_src
  · exact (rd_win C hi).2.2.1 (C.callee_stack hsp hSf (by decide) h)
  · obtain ⟨-, hax, hdx, -⟩ := hq
    have e29 : gC σHd [(.rax, 43), (.rdx, 44)] [] (hd.envAt k g st.data) d2 29 = g 29 := rfl
    have hbe : blk len (gC σHd [(.rax, 43), (.rdx, 44)] [] (hd.envAt k g st.data) d2) = blk len g := by rw [blk, blk, e29]
    refine ⟨hbe, ?_⟩
    rw [List.nil_append, ← hbe]
    refine tgtF C I rfl rfl rfl rfl rfl (fun j hj ↦ ?_) hA.base0 ⟨⟨⟨hw, h35, ?_, h36⟩, ?_⟩, ⟨hl 0, hl 1, hl 2⟩, hax, hdx⟩
    · match j, hj with
      | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h => exact hb _ h
    · show (hd.envAt k g st.data).base 13 + BitVec.ofInt 64 0 = _
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact (Env.base_eq (b := g 40) (n := 24) rfl).trans h40
    · exact (ha.congr fun i hi ↦ hsame _ (in_blk (by rwa [accW_size] at hi))).ghost e29

omit [Host] in
/-- The windows' end, as the code computes it. -/
theorem end_eval [Kraken.Labels] {n c : Nat} (h43 : env.vars 43 = off T c) (h44 : env.vars 44 = BitVec.ofNat 64 n) :
    (Sym.bin .add .W64 (.var 43) (.bin .shl .W64 (.var 44) (.lit 5))).eval env = off T (c + 32 * n) := by
  show BinOp.apply .add .W64 (env.vars 43) (BinOp.apply .shl .W64 (env.vars 44) (BitVec.ofNat 64 5)) = _
  rw [Lin.shl_apply _ (by decide), add64, h43, h44, show BitVec.ofNat 64 n <<< 5 = BitVec.ofNat 64 (32 * n) by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega]
  exact add_ofNat _ _ _

/-- **After the window function**: no window, or the first two limbs reversed. -/
theorem ac_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 ac (blk len) (PA wins words len T (reg m0 .rdx) w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g' st') ∨
      ∃ g', AtS k rt S fsz 24 σ0 m0 rv (blk len) (PR wins words len T (reg m0 .rdx) w) g' st') st := by
  have hb := bases hA (rs := []) rfl rfl
  obtain ⟨σ, H, -, ⟨hc, ha⟩, hl, h43, h44⟩ := id hA.p
  have hw := hc.1
  have h2 := (I.table.1.2 w (by have := I.count.2.2; omega)).1
  have hz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .and .W64 (.var 44) (.var 44)) (.lit 0)).eval (ac.envAt k g st.data) = c → (c = true ↔ (wins w).length = 0) := fun h ↦ by
    rw [zero_test _ h]
    show g 44 = 0 ↔ _
    rw [h44, ofNat_eq_zero (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wAc ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have h0 := (hz hc'.1).mp rfl
    refine .done _ (.inl ⟨_, edgeB C hb hA hm hpc okAcN ckW.1 (fun _ _ ↦ rfl) (fun _ _ _ b e _ h ↦ tgtF C I rfl rfl rfl rfl rfl b e h) ⟨hc, ?_⟩⟩)
    rw [← accN_last (i := 0) (by omega), accN_zero]
    exact arr_leaf C hA lmW.1 rfl (ww_edge okAcN) hm accW_size ha rfl
  · have h0 : 0 < (wins w).length := Nat.pos_of_ne_zero fun h ↦ absurd ((hz hc'.1).mpr h) (by decide)
    have hr := eval_revL (env := ac.envAt k g st.data) (.var 30) (.var 31)
    have hs : sameLow σAc := by unfold sameLow; decide +kernel
    have hk : keepsL σAc (wordL ++ [43, 44]) = true := by decide +kernel
    have hg := ghosts (k := k) (A := ac) (g := g) (st := st) hk
    refine .done _ (.inr ⟨_, edgeB C hb hA hm hpc okAc ckW.2.1 hs (fun _ _ _ b e _ h ↦ tgtF C I rfl rfl rfl rfl rfl b e h)
      ⟨⟨⟨hc.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), arr_leaf C hA lmW.1 rfl (ww_edge okAc) hm accW_size ha (gOf_low hs (by decide))⟩,
        hl.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), (hg 43 (by decide)).trans h43, (hg 44 (by decide)).trans h44⟩, h0, end_eval h43 h44, ?_, ?_⟩⟩)
    · exact hr.1.trans (congrArg BitVec.reverse hl.1)
    · exact hr.2.trans (congrArg BitVec.reverse hl.2.1)

/-- **Both masks made**: the first window. -/
theorem rv_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 rv (blk len) (PR wins words len T (reg m0 .rdx) w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtS k rt S fsz 24 σ0 m0 wh (blk len) (PW wins words len T (reg m0 .rdx) w 0) g' st') st := by
  have hb := bases hA (rs := []) rfl rfl
  obtain ⟨σ, H, -, ⟨⟨hc, ha⟩, hl, h43, h44⟩, h0, h45, h50, h51⟩ := id hA.p
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRv ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hs : sameLow (σRv wRv.S0) := gRv.1
  have hk : keepsL (σRv wRv.S0) (wordL ++ [45, 50, 51]) = true := gRv.2
  have hg := ghosts (k := k) (A := rv) (g := g) (st := st) hk
  refine .done _ ⟨_, edgeB C hb hA hm hpc okRv ckW.2.2.2.1 hs (fun _ _ _ b e _ h ↦ tgtW C I rfl rfl rfl rfl rfl b e h.1.1.1 h.2.1 h.2.2.1 h)
    ⟨⟨hc.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), hl.ghost fun j hj ↦ hg j (List.mem_append_left _ hj), (hg 45 (by decide)).trans h45, (hg 50 (by decide)).trans h50,
      (hg 51 (by decide)).trans h51, ?_, ?_⟩, h0, h43, arr_leaf C hA lmW.2.2.2.1 rfl (ww_edge okRv) hm accW_size ha (gOf_low hs (by decide))⟩⟩
  · show (lhs (frameW wRv.S0 200)).eval _ = _
    rw [eval_checkN rv_checks.1, Lin.eval_revS]
    exact congrArg BitVec.reverse hl.2.2
  · show (lhs (frameW wRv.S0 496)).eval _ = _
    rw [eval_checkN rv_checks.2]
    exact hl.2.1

/-- **The next word, or the return.** -/
theorem nx_step (hp : Placed code k) (C : Ctx rt S fsz 24 σ0 (ros T N words m0) m0) (I : Inp T f wins N words len m0)
    (hA : AtS k rt S fsz 24 σ0 m0 nx (blk len) (PN wins words len (reg m0 .rdx) w) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtS k rt S fsz 24 σ0 m0 hd (blk len) (PO wins words len (reg m0 .rdx) (w + 1)) g' st') ∨
      (st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧ WeightsPost rt S σ0 wins words len m0 st'.data)) st := by
  have hb := bases hA (rs := []) rfl rfl
  obtain ⟨σ, H, -, hc, ha⟩ := id hA.p
  obtain ⟨hw, h35, h40, h36⟩ := id hc
  have hwn := words_nw I.ptr
  have h24 : (Sym.bin .add .W64 (.lit 24) (.var 40)).eval (nx.envAt k g st.data) = off (reg m0 .rdx) (24 * (w + 1)) := by
    show BinOp.apply .add .W64 (BitVec.ofNat 64 24) (g 40) = _
    rw [add64, h40, BitVec.add_comm, show off (reg m0 .rdx) (24 * w) + BitVec.ofNat 64 24 = reg m0 .rdx + BitVec.ofNat 64 (24 * w + 24) from add_ofNat _ _ _]
    rfl
  have hz : ∀ {c : Bool}, (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 24) (.var 40)) (.var 36)).eval (nx.envAt k g st.data) = c → (c = true ↔ w + 1 = words.length) := fun h ↦ by
    rw [eq_test h, h24]
    show _ = g 36 ↔ _
    rw [h36]
    refine ⟨fun e ↦ ?_, fun e ↦ by rw [e]⟩
    have e1 : BitVec.ofNat 64 (24 * (w + 1)) = BitVec.ofNat 64 (24 * words.length) := by
      have := congrArg (fun x ↦ x - reg m0 .rdx) e
      simpa only [off, BitVec.add_comm (reg m0 .rdx), BitVec.add_sub_cancel] using this
    have hlen : 24 * words.length < 2 ^ 64 := by
      have := I.table.1.1
      have := I.count.2.2
      unfold NoWrap at *
      omega
    have := (ofNat_inj (by omega) hlen).mp e1
    omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wNx ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hc', hpc⟩ ↦ ?_, fun st' ⟨hm, hc', hpc⟩ ↦ ?_, trivial⟩
  · have he := (hz hc'.1).mp rfl
    obtain ⟨e1, e2, σ', H0, H', -, hpost, hng⟩ := AtS.exit C hA hm hpc okNxR lmW.2.2.1
    obtain ⟨s1, s2⟩ := stNx
    have h1 : (nx.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := by rw [← hA.base1]; rfl
    have u0 := word_leaf hm h1 s1 (j := 0) rfl (by decide)
    have u1 := word_leaf hm h1 s1 (j := 1) rfl (by decide)
    have u2 := word_leaf hm h1 s1 (j := 2) rfl (by decide)
    have g8 : g 8 = BitVec.ofNat 64 len := (hA.fixed.regs .r8).trans I.length.1
    have g8' : (g 8).toNat = len := by rw [g8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := I.length.2.2.2; omega)]
    have ha' := arr_leaf C hA lmW.2.2.1 rfl (ww_exit okNxR) hm accW_size ha rfl
    rw [he, ← weightsOf_accW] at ha'
    have hsz : (weightsOf wins words len).toList.length = len := by rw [weightsOf_accW, Array.length_toList, accW_size]
    refine .done _ (.inr ⟨e1, e2, σ', g 29, hpost, hng, H'.hole, H'.df, ?_, ?_, ?_, ?_⟩)
    · refine ⟨⟨len, ?_, u1, ?_, by rw [hsz], by have := I.length.2.2.2; omega, ha.1, ha.2.1⟩, ha'.2.2⟩
      · rw [show reg m0 .rdi = reg m0 .rdi + BitVec.ofNat 64 (0 + 8 * 0) from (BitVec.add_zero _).symm, ← g8']
        exact u0
      · rw [hsz, ← g8']
        exact u2
    · rw [show reg m0 .rdi = reg m0 .rdi + BitVec.ofNat 64 (0 + 8 * 0) from (BitVec.add_zero _).symm, ← g8']
      exact u0
    · rw [H'.live]; rfl
    · exact H'.fresh C (List.mem_singleton_self _) (by have := I.length.2.2.1; omega)
  · have he : w + 1 ≠ words.length := fun h ↦ absurd ((hz hc'.1).mpr h) (by decide)
    have hs : sameLow σNx := by unfold sameLow; decide +kernel
    refine .done _ (.inl ⟨_, edgeB C hb hA hm hpc okNx ckW.2.2.1 hs (fun _ _ _ b e _ h ↦ tgtH C I b e h)
      ⟨⟨by omega, ?_, h24, h36⟩, arr_leaf C hA lmW.2.1 rfl (ww_edge okNx) hm accW_size ha (gOf_low hs (by decide))⟩⟩)
    show BinOp.apply .add .W64 (g 35) (BitVec.ofNat 64 1) = _
    rw [add64, h35, ← BitVec.ofNat_add]

end

end ProverAsm.Verifier.X64.WeightsOf
