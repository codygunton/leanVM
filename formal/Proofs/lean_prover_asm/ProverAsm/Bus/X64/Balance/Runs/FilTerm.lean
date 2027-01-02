module

public import ProverAsm.Bus.X64.Balance.Runs.FilSearch
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A term is added to the delta in `leaf::prove_balance` (directives 2034 to 2164)

`term_push`: a term with a new source is pushed (2064 to 2087). `term_hit`: the coefficients are summed (2125 to 2087), and an entry that is then zero is removed (`term_drop`, 2146). `terms_all`: all terms of block `j + 1` (2034 to 2164).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt filledOf SrcW term_of_words limbW_add eq_zero_iff uT dts dts_succ addTerm_push addTerm_found swapRemove_get swapRemove_size)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

public section

section
variable {d d' : DataMem} {p : BitVec 64} {ts ts' : Array Term} {N : Nat}

/-- **One entry of a buffer of terms is written**, the others are kept. -/
theorem TermsIn.patch {e : Nat} (h : TermsIn d p ts) (hN : ts'.size ≤ N) (hb : ∀ i, i < 48 * N → (i < 48 * e ∨ 48 * e + 48 ≤ i) → d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) (hk : ∀ k, k < ts'.size → k ≠ e → k < ts.size ∧ ts'.getD k default = ts.getD k default)
    (he : e < ts'.size → TermAt d' (off p (48 * e)) (ts'.getD e default)) : TermsIn d' p ts' := fun k hk' ↦ by
  rw [← getD_term hk']
  by_cases h0 : k = e
  · subst h0
    exact he hk'
  · obtain ⟨h1, h2⟩ := hk k hk' h0
    rw [h2, getD_term h1]
    refine term_moved (h k h1) fun i hi ↦ ?_
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hb _ (by omega) (by omega)

theorem slot_eval [Host] {env : Env} {a b : Sym} {n : Nat} (ha : a.eval env = p) (hb : b.eval env = BitVec.ofNat 64 n) : (Sym.bin .add .W64 a (m48 b)).eval env = off p (48 * n) := by
  have := m48_eval hb
  show BinOp.apply .add .W64 (a.eval env) ((m48 b).eval env) = _
  rw [this, ha, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq]

theorem decS_eval [Host] {env : Env} {v : Sym} {n : Nat} (h : v.eval env = BitVec.ofNat 64 n) (h0 : 0 < n) : (decS v).eval env = BitVec.ofNat 64 (n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [decS, Sym.eval, h]
  show BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = BitVec.ofNat 64 n
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem xorS_eval [Host] {env : Env} {a b : Sym} {x y : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hb : b.eval env = BitVec.ofNat 64 y) : (xorS a b).eval env = BitVec.ofNat 64 (x ^^^ y) := by
  simp only [xorS, Sym.eval, ha, hb]
  exact BitVec.ofNat_xor.symm

end

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb dv dv' : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {σ' : RtState} {js : List Nat} {j t : Nat} {tp : BitVec 64} {ts ts' : Array Term}
  {R : MachineState → Prop}

/-- **The term that a walk wrote** to its region 1. -/
theorem slot_term {A : Cut2} {g : Nat → BitVec 64} {lf : Leaf} {st2 : MachineState} {x : BitVec 64} {rs : List (BitVec 64 × Nat)} {v0 v1 v2 v3 v4 v5 : Sym} {w0 w8 w16 : BitVec 64} {u : Term} (W : Walk k c own σ' lines ((x, 48) :: rs) A g st) (hl : lf.Holds (A.envAt k g st.data) k st2)
    (h : (hasWord A lf.S 1 0 v0 && (hasWord A lf.S 1 8 v1 && (hasWord A lf.S 1 16 v2 && (hasWord A lf.S 1 24 v3 && (hasWord A lf.S 1 32 v4 && hasWord A lf.S 1 40 v5))))) = true) (hs : SrcW w0 w8 w16 u.1) (e0 : v0.eval (A.envAt k g st.data) = w0) (e1 : v1.eval (A.envAt k g st.data) = w8) (e2 : v2.eval (A.envAt k g st.data) = w16)
    (e3 : v3.eval (A.envAt k g st.data) = BitVec.ofNat 64 (limbW u.2 0)) (e4 : v4.eval (A.envAt k g st.data) = BitVec.ofNat 64 (limbW u.2 1)) (e5 : v5.eval (A.envAt k g st.data) = BitVec.ofNat 64 (limbW u.2 2)) : TermAt st2.data.dmem x u := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have hr : 1 ≤ ((x, 48) :: rs).length := Nat.succ_le_succ (Nat.zero_le _)
  have h0 := W.word hl h0 (by decide) hr
  have h1 := W.word hl h1 (by decide) hr
  have h2 := W.word hl h2 (by decide) hr
  have h3 := W.word hl h3 (by decide) hr
  have h4 := W.word hl h4 (by decide) hr
  have h5 := W.word hl h5 (by decide) hr
  rw [e0, show adr c ((x, 48) :: rs) 1 0 = x from off_zero _] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  exact term_of_words hs (wordU h0) (wordU h1) (wordU h2) fun i hi ↦ match i, hi with | 0, _ => uw h3 (limbW_lt _ _) | 1, _ => uw h4 (limbW_lt _ _) | 2, _ => uw h5 (limbW_lt _ _)

/-- The blocks beside the delta's buffer. -/
theorem dv_ne {A B : List (BitVec 64 × Nat)} (hb : Body c σ' lines (vb 48 dv ++ A ++ B) 0 m) (h0 : dv.2 ≠ 0) : ∀ b' ∈ A ++ B, b' ∈ vb 48 dv ++ A ++ B ∧ b' ≠ (dv.1, 48 * dv.2) := fun b' hb' ↦ by
  rw [List.append_assoc, vb_pos h0] at *
  exact ⟨List.mem_append_right _ hb', fun e ↦ (List.nodup_cons.mp (ProverAsm.Whir.Open.own_nodup hb.call)).1 (e ▸ hb')⟩

/-- **A term with a new source is stored** where there is room (2071 to 2087). -/
theorem term_store {w0 w8 w16 : BitVec 64} {u : Term} (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : Cand c bs buf own1 lines d1 js ps fb ft j tp dv ts t w0 w8 w16 u st.data) (hr : ts.size < dv.2) (hpc : st.pc = Host.addrOf (k + 2071)) (hs : Reaches s0 st)
    (cont : ∀ st', Dl c bs buf own1 lines d1 js ps fb ft j tp dv (ts.push u) t st'.data → st'.pc = Host.addrOf (k + 2087) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  obtain ⟨σ1, hb⟩ := h.dl.win.fil.held.body
  have hd : (dv.1, 48 * dv.2) ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega)))
  have W : Walk k c _ _ _ _ flS _ _ := walkR (i := 2071) (rsN := [(18, 48)]) (regs := [(.rbx, .var 19), (.r13, .var 20), (.r12, .var 21), (.r15, .var 22), (.rbp, .var 23)]) (words := [Whir.Rec.Kit.fw 32 (.var 24), Whir.Rec.Kit.fw 64 (.var 25), Whir.Rec.Kit.fw 16 (.var 26)]) (ret := 0) (al := [(.bin .add .W64 (.var 19) (m48 (.var 20)), 1, 0)]) (os := []) (vs := [off dv.1 (48 * ts.size), dv.1, BitVec.ofNat 64 ts.size, w0, w8, w16, BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2)]) hE C.placed (by omega) hb hpc
    (fun r hr' ↦ by obtain rfl := List.mem_singleton.mp hr'; exact ⟨Nat.zero_lt_succ 47, _, hd, 48 * ts.size, rfl, show 48 * ts.size + 48 ≤ 48 * dv.2 by omega⟩) (List.pairwise_singleton _ _)
    ⟨rv h.dl.rbx, rv h.dl.r13, rv h.r12, rv h.r15, rv h.rbp, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.l0)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.l1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.l2)⟩, trivial⟩
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (slot_eval var_eval var_eval).trans (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go flS_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flSLf, entW, wordsIn, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨⟨l0, l1⟩, x1, x2⟩, f1⟩, ws⟩ := hlf
  obtain ⟨b1, t1, o1, r1⟩ := W.wrote (p := dv.1) (N := 48 * dv.2) (x := off dv.1 (48 * ts.size)) (n := 48) (j := 0) hl l1 (by decide) rfl hd (by decide) rfl (by omega)
  have t1 := t1 _ (dv_ne hb (by omega))
  have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
  rw [add1_nat var_eval] at f1
  have hlt := (ProverAsm.Whir.Open.own_live hb.call hd).2.2.2.1
  simp only at hlt
  refine cont st1 (h.dl.step b1 t1 (by decide) (by decide) (h.dl.terms.patch (e := ts.size) (N := dv.2) (by rw [Array.size_push]; omega) o1 (fun k' h1 h2 ↦ ?_) fun h1 ↦ ?_) (by rw [Array.size_push]; omega) h.dl.ok (t1.fw h.dl.cap (by decide) (by decide)) (t1.fw h.dl.ptr (by decide) (by decide)) (by rw [Array.size_push]; exact uwF f1 (by omega)) ((regIs_eval hl x1).trans var_eval)
    (by rw [Array.size_push]; exact (regIs_eval hl x2).trans (add1_nat var_eval)) (r1 _ (by simp))) (at_pc hl (beq_iff_eq.mp l0)) hs1
  · rw [Array.size_push] at h1
    have h3 : k' < ts.size := by omega
    exact ⟨h3, by simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, h2]⟩
  · rw [show (ts.push u).getD ts.size default = u by simp [Array.getD_eq_getD_getElem?]]
    exact slot_term W hl (by simp only [Bool.and_eq_true]; exact ws) h.src var_eval var_eval var_eval var_eval var_eval var_eval

/-- **A term with a new source is pushed** (2064 to 2087), or a refused allocation. -/
theorem term_push {w0 w8 w16 : BitVec 64} {u : Term} (C : GrpCtx k Sr c bs buf own1 d1 s0) (hL : FilLib c Sr) (h : Cand c bs buf own1 lines d1 js ps fb ft j tp dv ts t w0 w8 w16 u st.data) (hpc : st.pc = Host.addrOf (k + 2064)) (hs : Reaches s0 st) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (cont : ∀ dv st', Dl c bs buf own1 lines d1 js ps fb ft j tp dv (ts.push u) t st'.data → st'.pc = Host.addrOf (k + 2087) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hle := h.dl.le
  obtain ⟨σ1, hb⟩ := h.dl.win.fil.held.body
  have hlt : 48 * dv.2 < 2 ^ 61 := by
    by_cases h0 : dv.2 = 0
    · rw [h0]; decide
    · exact (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_left _ (List.mem_append_left _ (vb_mem h0)))).2.2.2.1
  have W : Walk k c _ _ _ _ flQ _ _ := walkL (i := 2064) (regs := [(.r13, .var 18)]) (words := [Whir.Rec.Kit.fw 272 (.var 19)]) (ret := 2070) (vs := [BitVec.ofNat 64 ts.size, BitVec.ofNat 64 dv.2]) hE C.placed (by omega) hb hpc ⟨rv h.dl.r13, trivial⟩ ⟨⟨rfl, by decide, Nat.zero_le _, wv (wn h.dl.cap)⟩, trivial⟩
  refine W.go flQ_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flQLf, atStill, Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ | ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩
  · have hn := ne_true (has_eval l2 hl.2.1)
    ev at hn
    obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
    refine term_store C (h.keep b1 t1 fun r hr ↦ ?_) (Nat.lt_of_le_of_ne hle fun e ↦ hn (by rw [e])) (at_pc hl (beq_iff_eq.mp l0)) hs1 (cont dv)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
    · exact ((regIs_eval hl l3).trans var_eval).trans h.dl.r13.symm
    · exact r1 _ (by simp)
    · exact r1 _ (by simp)
  · have hn := ne_false (has_eval l2 hl.2.1)
    ev at hn
    have hn := congrArg BitVec.toNat hn
    rw [nat64 (by omega), nat64 (by omega)] at hn
    obtain ⟨p1, p2, b1, t1, r1⟩ := W.calls hl l1 (by decide)
    rw [List.append_assoc] at b1
    refine b1.growOne (size := 48) (o := 272) (ts := dv) C.jobs term_grow_callee hL.term hE (by omega) p1 (by decide) (by rw [regIs_eval hl l4]; exact W.frP _) (t1.fw h.dl.cap (by decide) (by decide)) (t1.fw h.dl.ptr (by decide) (by decide)) (by omega) hs1 hR fun σ2 dv' st2 p3 b2 t2 r2 z1 z2 hc h0 h8 hm s2 ↦ ?_
    have b2' : Body c σ2 lines (vb 48 dv' ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) 0 st2.data := by rw [List.append_assoc]; exact b2
    have W3 : Walk k c _ _ _ _ flR _ _ := walkL (i := 2070) (regs := []) (words := [Whir.Rec.Kit.fw 280 (.var 18)]) (ret := 0) (vs := [dv'.1]) hE C.placed (by omega) b2' (p3.trans p2) trivial ⟨⟨rfl, by decide, Nat.zero_le _, wv z2⟩, trivial⟩
    refine W3.go flR_walk s2 fun lf3 st3 hlf3 hl3 hs3 ↦ ?_
    simp only [flRLf, atStill, Bool.and_eq_true] at hlf3
    obtain ⟨⟨q0, q1⟩, q2⟩ := hlf3
    obtain ⟨b3, t3, r3⟩ := W3.still hl3 q1 (by decide)
    have t13 : Stay c [(0, 0), (272, 288)] ((balancePs c.m0, 288) :: (lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1))) st.data st3.data :=
      ((⟨t1.fr.mono (by decide), t1.own.sub (sub_X _)⟩ : Stay c [(0, 0), (272, 288)] _ _ _).more t2 (fun _ h ↦ h) (by decide)).more t3 (sub_X _) (by decide)
    have t3' : Stay c [(272, 288)] _ st1.data st3.data := t2.more t3 (sub_X _) (by decide)
    have e1 : Eqs st.data.dmem st1.data.dmem dv.1 (48 * dv.2) := t1.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) (Nat.le_refl _))
    have e3 : Eqs st2.data.dmem st3.data.dmem dv'.1 (48 * dv'.2) := t3.held (held_vb (b := dv') (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) (Nat.le_refl _))
    have hcap : dv.2 ≤ dv'.2 := by rw [hc]; omega
    have hT : TermsIn st3.data.dmem dv'.1 ts := ((h.dl.terms.move ((Eqs.moved e1).head (by omega))).move (fun i hi ↦ hm i (by omega))).move ((Eqs.moved e3).head (by omega))
    have rg : ∀ r ∈ [Reg64.r12, .r14, .r15, .rbp], reg st3.data r = reg st.data r := fun r hr ↦ (r3 r (by revert hr; cases r <;> simp)).trans ((r2 r (by revert hr; cases r <;> simp [calleeSaved])).trans (r1 r hr))
    have e13 : reg st3.data .r13 = BitVec.ofNat 64 ts.size := (r3 _ (by simp)).trans ((r2 _ rfl).trans ((regIs_eval hl l3).trans var_eval))
    have fr3 : ∀ {o v : Nat}, FW c st2.data o v → o + 8 ≤ 2528 → FW c st3.data o v := fun hw ho ↦ t3.fw hw rfl ho
    refine term_store C (dv := dv') (st := st3) ⟨h.dl.step b3 t13 (by decide) (by decide) hT (by omega) ⟨h0, h8⟩ (fr3 z1 (by decide)) (fr3 z2 (by decide)) (t13.fw h.dl.size (by decide) (by decide)) ((regIs_eval hl3 q2).trans var_eval) e13 (rg _ (by simp)), h.src, (rg _ (by simp)).trans h.r12, (rg _ (by simp)).trans h.r15, (rg _ (by simp)).trans h.rbp,
      t13.fw h.l0 (by decide) (by decide), t13.fw h.l1 (by decide) (by decide), t13.fw h.l2 (by decide) (by decide)⟩ (by rw [hc]; omega) (at_pc hl3 (beq_iff_eq.mp q0)) hs3 (cont dv')

/-- **The entry `e` is removed** by `swap_remove` (2146 to 2087). -/
theorem term_drop {e : Nat} (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : Dl c bs buf own1 lines d1 js ps fb ft j tp dv ts t st.data) (he : e < ts.size) (eax : reg st.data .rax = BitVec.ofNat 64 (48 * e)) (hpc : st.pc = Host.addrOf (k + 2146)) (hs : Reaches s0 st)
    (cont : ∀ st', Dl c bs buf own1 lines d1 js ps fb ft j tp dv (swapRemove ts e) t st'.data → st'.pc = Host.addrOf (k + 2087) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hle := h.le
  obtain ⟨σ1, hb⟩ := h.win.fil.held.body
  have hd : (dv.1, 48 * dv.2) ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega)))
  have hlv := ProverAsm.Whir.Open.own_live hb.call hd
  have hlt := hlv.2.2.2.1
  simp only at hlt
  obtain ⟨n, hn⟩ : ∃ n, ts.size = n + 1 := ⟨ts.size - 1, by omega⟩
  obtain ⟨u, eu⟩ : ∃ u, u = ts.getD n default := ⟨_, rfl⟩
  have hu : TermAt st.data.dmem (off dv.1 (48 * n)) u := by rw [eu, getD_term (by omega)]; exact h.terms n (by omega)
  obtain ⟨w0, w8, w16, hsw, z0, z8, z16, z24, z32, z40⟩ := term_words hu (mapped_sub hlv.1 (by simp only; omega))
  have fin : ∀ st1, Body c σ1 lines (vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) 0 st1.data → Stay c [(288, 296)] ((balancePs c.m0, 288) :: (lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1))) st.data st1.data →
      (∀ i, i < 48 * dv.2 → (i < 48 * e ∨ 48 * e + 48 ≤ i) → st1.data.dmem.get? (dv.1 + BitVec.ofNat 64 i) = st.data.dmem.get? (dv.1 + BitVec.ofNat 64 i)) → TermAt st1.data.dmem (off dv.1 (48 * e)) u → reg st1.data .r14 = reg st.data .r14 → reg st1.data .rbx = dv.1 → reg st1.data .r13 = BitVec.ofNat 64 n → FW c st1.data 288 n →
      st1.pc = Host.addrOf (k + 2087) → Reaches s0 st1 → Eventually (step1 Host.exe) R st1 := by
    intro st1 b1 t1 o1 h1 e14 ebx e13 f1 p1 hs1
    have hsz : (swapRemove ts e).size = n := by rw [swapRemove_size, hn]; rfl
    refine cont st1 (h.step b1 t1 (by decide) (by decide) (h.terms.patch (e := e) (N := dv.2) (by omega) o1 (fun k' h2 h3 ↦ ?_) fun h2 ↦ ?_) (by omega) h.ok (t1.fw h.cap (by decide) (by decide)) (t1.fw h.ptr (by decide) (by decide)) (by rw [hsz]; exact f1) ebx (by rw [hsz]; exact e13) e14) p1 hs1
    · rw [swapRemove_get he (by omega), ite_eq_right h3]
      exact ⟨by omega, rfl⟩
    · rw [swapRemove_get he (by omega), ite_eq_left rfl, hn]
      exact (eu ▸ h1 : TermAt _ _ (ts.getD n default))
  have bits : ∀ i, limbW u.2 i < 2 ^ 64 := fun i ↦ limbW_lt _ _
  have ho1 : (off dv.1 (48 * e), 48).2 = 48 := rfl
  have h13 : reg st.data .r13 = BitVec.ofNat 64 (n + 1) := by rw [h.r13, hn]
  by_cases h0 : e = n
  · subst h0
    have W : Walk k c _ _ _ _ flP _ _ := walkR (i := 2146) (rsN := [(18, 48)]) (regs := [(.rax, .var 19), (.rbx, .var 20), (.r13, .var 21)]) (words := [⟨1, 0, 8, .var 22⟩, ⟨1, 8, 8, .var 23⟩, ⟨1, 16, 8, .var 24⟩, ⟨1, 24, 8, .var 25⟩, ⟨1, 32, 8, .var 26⟩, ⟨1, 40, 8, .var 27⟩]) (ret := 0) (al := [(.bin .add .W64 (.var 20) (.var 19), 1, 0), (.bin .add .W64 (.var 20) (m48 (decS (.var 21))), 1, 0)]) (os := []) (vs := [off dv.1 (48 * e), BitVec.ofNat 64 (48 * e), dv.1, BitVec.ofNat 64 (e + 1), w0, w8, w16, BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2)]) hE C.placed (by omega) hb hpc
      (fun r hr' ↦ by obtain rfl := List.mem_singleton.mp hr'; exact ⟨Nat.zero_lt_succ 47, _, hd, 48 * e, rfl, show 48 * e + 48 ≤ 48 * dv.2 by omega⟩) (List.pairwise_singleton _ _)
      ⟨rv eax, rv h.rbx, rv h13, trivial⟩ ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv (by rw [show adr c _ 1 0 = off dv.1 (48 * e) from off_zero _]; exact z0)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z8⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z16⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z24⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z32⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z40⟩, trivial⟩
      (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq
        · ev
          exact (BitVec.add_zero _).symm
        · obtain rfl := List.mem_singleton.mp hq
          exact (slot_eval var_eval (decS_eval (n := e + 1) var_eval (Nat.succ_pos _))).trans (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
    refine W.go flP_walk hs fun lf st1 hlf hl hs1 ↦ ?_
    simp only [flPLf, entW, wordsIn, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
    obtain ⟨⟨⟨⟨l0, l1⟩, x1, x2⟩, f1⟩, ws⟩ := hlf
    obtain ⟨b1, t1, o1, r1⟩ := W.wrote (p := dv.1) (N := 48 * dv.2) (x := off dv.1 (48 * e)) (n := 48) (j := 0) hl l1 (by decide) rfl hd (by decide) rfl (by omega)
    have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
    rw [decS_eval (n := e + 1) var_eval (Nat.succ_pos _)] at f1
    exact fin st1 b1 (t1 _ (dv_ne hb (by omega))) o1 (slot_term W hl (by simp only [Bool.and_eq_true]; exact ws) hsw var_eval var_eval var_eval var_eval var_eval var_eval) (r1 _ (by simp)) ((regIs_eval hl x1).trans var_eval) ((regIs_eval hl x2).trans (decS_eval (n := e + 1) var_eval (Nat.succ_pos _))) (uwF f1 (by omega)) (at_pc hl (beq_iff_eq.mp l0)) hs1
  · have W : Walk k c _ _ _ _ flP2 _ _ := walkR (i := 2146) (rsN := [(18, 48), (28, 48)]) (regs := [(.rax, .var 19), (.rbx, .var 20), (.r13, .var 21)]) (words := [⟨2, 0, 8, .var 22⟩, ⟨2, 8, 8, .var 23⟩, ⟨2, 16, 8, .var 24⟩, ⟨2, 24, 8, .var 25⟩, ⟨2, 32, 8, .var 26⟩, ⟨2, 40, 8, .var 27⟩]) (ret := 0) (al := [(.bin .add .W64 (.var 20) (.var 19), 1, 0), (.bin .add .W64 (.var 20) (m48 (decS (.var 21))), 2, 0)]) (os := []) (vs := [off dv.1 (48 * e), BitVec.ofNat 64 (48 * e), dv.1, BitVec.ofNat 64 (n + 1), w0, w8, w16, BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2), off dv.1 (48 * n)]) hE C.placed (by omega) hb hpc
      (fun r hr' ↦ by
        rcases List.mem_cons.mp hr' with rfl | hr'
        · exact ⟨Nat.zero_lt_succ 47, _, hd, 48 * e, rfl, show 48 * e + 48 ≤ 48 * dv.2 by omega⟩
        · obtain rfl := List.mem_singleton.mp hr'
          exact ⟨Nat.zero_lt_succ 47, _, hd, 48 * n, rfl, show 48 * n + 48 ≤ 48 * dv.2 by omega⟩)
      (List.pairwise_cons.mpr ⟨fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact slots_apart hlv.2.1 h0 (show 48 * e + 48 ≤ 48 * dv.2 by omega) (show 48 * n + 48 ≤ 48 * dv.2 by omega) (Nat.zero_lt_succ 47), List.pairwise_singleton _ _⟩)
      ⟨rv eax, rv h.rbx, rv h13, trivial⟩ ⟨⟨rfl, by decide, (by decide : 2 ≤ 2), wv (by rw [show adr c _ 2 0 = off dv.1 (48 * n) from off_zero _]; exact z0)⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv z8⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv z16⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv z24⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv z32⟩, ⟨rfl, by decide, (by decide : 2 ≤ 2), wv z40⟩, trivial⟩
      (fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hq
        · ev
          exact (BitVec.add_zero _).symm
        · obtain rfl := List.mem_singleton.mp hq
          exact (slot_eval var_eval (decS_eval (n := n + 1) var_eval (Nat.succ_pos _))).trans (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
    refine W.go flP2_walk hs fun lf st1 hlf hl hs1 ↦ ?_
    simp only [flPLf, entW, wordsIn, regsAre, frsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
    obtain ⟨⟨⟨⟨l0, l1⟩, x1, x2⟩, f1⟩, ws⟩ := hlf
    obtain ⟨b1, t1, o1, r1⟩ := W.wrote (p := dv.1) (N := 48 * dv.2) (x := off dv.1 (48 * e)) (n := 48) (j := 0) hl l1 (by decide) rfl hd (by decide) rfl (by omega)
    have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
    rw [decS_eval (n := n + 1) var_eval (Nat.succ_pos _)] at f1
    exact fin st1 b1 (t1 _ (dv_ne hb (by omega))) o1 (slot_term W hl (by simp only [Bool.and_eq_true]; exact ws) hsw var_eval var_eval var_eval var_eval var_eval var_eval) (r1 _ (by simp)) ((regIs_eval hl x1).trans var_eval) ((regIs_eval hl x2).trans (decS_eval (n := n + 1) var_eval (Nat.succ_pos _))) (uwF f1 (by omega)) (at_pc hl (beq_iff_eq.mp l0)) hs1

/-- **A term whose source the entry `e` has** (2125 to 2087): the coefficients are summed, and a zero entry is removed. -/
theorem term_hit {w0 w8 w16 : BitVec 64} {u : Term} {e : Nat} (C : GrpCtx k Sr c bs buf own1 d1 s0) (h : Cand c bs buf own1 lines d1 js ps fb ft j tp dv ts t w0 w8 w16 u st.data) (he : e < ts.size) (ecx : reg st.data .rcx = BitVec.ofNat 64 e) (hsr : ts[e].1 = u.1) (hf : ∀ e' (h' : e' < e), ts[e'].1 ≠ u.1)
    (hpc : st.pc = Host.addrOf (k + 2125)) (hs : Reaches s0 st) (cont : ∀ st', Dl c bs buf own1 lines d1 js ps fb ft j tp dv (addTerm ts u) t st'.data → st'.pc = Host.addrOf (k + 2087) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hle := h.dl.le
  obtain ⟨σ1, hb⟩ := h.dl.win.fil.held.body
  have hd : (dv.1, 48 * dv.2) ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega)))
  have hlv := ProverAsm.Whir.Open.own_live hb.call hd
  obtain ⟨v, ev'⟩ : ∃ v, v = ts[e] := ⟨_, rfl⟩
  have hv : TermAt st.data.dmem (off dv.1 (48 * e)) v := ev' ▸ h.dl.terms e he
  obtain ⟨y0, y8, y16, hsw, z0, z8, z16, z24, z32, z40⟩ := term_words hv (mapped_sub hlv.1 (by simp only; omega))
  rw [ev', hsr] at hsw
  rw [addTerm_found he hsr fun k' _ h2 ↦ hf k' h2, ← ev'] at cont
  obtain ⟨cc, ec⟩ : ∃ cc, cc = v.2 + u.2 := ⟨_, rfl⟩
  rw [← ec] at cont
  have W : Walk k c _ _ _ _ flO _ _ := walkR (i := 2125) (rsN := [(18, 48)]) (regs := [(.rbx, .var 19), (.rcx, .var 20), (.r13, .var 27)]) (words := [⟨1, 0, 8, .var 28⟩, ⟨1, 8, 8, .var 29⟩, ⟨1, 16, 8, .var 30⟩, ⟨1, 24, 8, .var 21⟩, ⟨1, 32, 8, .var 22⟩, ⟨1, 40, 8, .var 23⟩, Whir.Rec.Kit.fw 32 (.var 24), Whir.Rec.Kit.fw 64 (.var 25), Whir.Rec.Kit.fw 16 (.var 26)]) (ret := 0) (al := [(.bin .add .W64 (.var 19) (m48 (.var 20)), 1, 0)]) (os := []) (vs := [off dv.1 (48 * e), dv.1, BitVec.ofNat 64 e, BitVec.ofNat 64 (limbW v.2 0), BitVec.ofNat 64 (limbW v.2 1), BitVec.ofNat 64 (limbW v.2 2), BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2), BitVec.ofNat 64 ts.size, y0, y8, y16]) hE C.placed (by omega) hb hpc
    (fun r hr' ↦ by obtain rfl := List.mem_singleton.mp hr'; exact ⟨Nat.zero_lt_succ 47, _, hd, 48 * e, rfl, show 48 * e + 48 ≤ 48 * dv.2 by omega⟩) (List.pairwise_singleton _ _)
    ⟨rv h.dl.rbx, rv ecx, rv h.dl.r13, trivial⟩ ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv (by rw [show adr c _ 1 0 = off dv.1 (48 * e) from off_zero _]; exact z0)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z8⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z16⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z24⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z32⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z40⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.l0)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.l1)⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.l2)⟩, trivial⟩
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (slot_eval var_eval var_eval).trans (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
  refine W.go flO_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flOLf, wordsIn, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, x1, x2⟩, ws⟩, hlf⟩ := hlf
  obtain ⟨b1, t1, o1, r1⟩ := W.wrote (p := dv.1) (N := 48 * dv.2) (x := off dv.1 (48 * e)) (n := 48) (j := 0) hl l1 (by decide) rfl hd (by decide) rfl (by omega)
  have t1 := t1 _ (dv_ne hb (by omega))
  have hlim : ∀ i, limbW cc i = limbW v.2 i ^^^ limbW u.2 i := fun i ↦ by rw [ec, limbW_add]
  have hT : TermAt st1.data.dmem (off dv.1 (48 * e)) (u.1, cc) := slot_term W hl (by simp only [Bool.and_eq_true]; exact ws) hsw var_eval var_eval var_eval ((xorS_eval var_eval var_eval).trans (by rw [hlim, Nat.xor_comm])) ((xorS_eval var_eval var_eval).trans (by rw [hlim])) ((xorS_eval var_eval var_eval).trans (by rw [hlim]))
  have hsz : (ts.setIfInBounds e (u.1, cc)).size = ts.size := Array.size_setIfInBounds
  have D : Dl c bs buf own1 lines d1 js ps fb ft j tp dv (ts.setIfInBounds e (u.1, cc)) t st1.data := by
    refine h.dl.step b1 t1 (by decide) (by decide) (h.dl.terms.patch (e := e) (N := dv.2) (by omega) o1 (fun k' h2 h3 ↦ ?_) fun h2 ↦ ?_) (by omega) h.dl.ok (t1.fw h.dl.cap (by decide) (by decide)) (t1.fw h.dl.ptr (by decide) (by decide)) (by rw [hsz]; exact t1.fw h.dl.size (by decide) (by decide)) ((regIs_eval hl x1).trans var_eval) (by rw [hsz]; exact (regIs_eval hl x2).trans var_eval) (r1 _ (by simp))
    · exact ⟨by omega, by simp [Array.getD_eq_getD_getElem?, Ne.symm h3]⟩
    · rw [show (ts.setIfInBounds e (u.1, cc)).getD e default = (u.1, cc) by simp [Array.getD_eq_getD_getElem?, he]]
      exact hT
  have hz : ∀ i, limbW cc i = 0 ↔ limbW v.2 i = limbW u.2 i := fun i ↦ by rw [hlim]; exact Nat.xor_eq_zero_iff
  have hxx : (xorS (.var 24) (.var 21)).eval (flO.envAt k (pG c.m0 [off dv.1 (48 * e), dv.1, BitVec.ofNat 64 e, BitVec.ofNat 64 (limbW v.2 0), BitVec.ofNat 64 (limbW v.2 1), BitVec.ofNat 64 (limbW v.2 2), BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2), BitVec.ofNat 64 ts.size, y0, y8, y16]) st.data) = BitVec.ofNat 64 (limbW cc 0) :=
    (xorS_eval var_eval var_eval).trans (by rw [hlim, Nat.xor_comm])
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
  rcases hlf with ⟨m0, m1⟩ | ⟨⟨⟨⟨m0, m1⟩, m2⟩, m3⟩, m4⟩
  · have hne : cc ≠ 0 := fun h0 ↦ by
      have h0 := (eq_zero_iff cc).mp h0
      rcases m1 with (m1 | m1) | m1
      · have := ne_true (has_eval m1 hl.2.1)
        rw [hxx, h0 0 (by decide)] at this
        exact this (by simp only [Sym.eval])
      · have := ne_true (has_eval m1 hl.2.1)
        ev at this
        exact this (by rw [(hz 1).mp (h0 1 (by decide))])
      · have := ne_true (has_eval m1 hl.2.1)
        ev at this
        exact this (by rw [(hz 2).mp (h0 2 (by decide))])
    rw [ite_eq_right hne] at cont
    exact cont st1 D (at_pc hl (beq_iff_eq.mp m0)) hs1
  · have h0 : cc = 0 := by
      refine (eq_zero_iff cc).mpr fun i hi ↦ ?_
      have a0 := ne_false (has_eval m1 hl.2.1)
      have a1 := ne_false (has_eval m2 hl.2.1)
      have a2 := ne_false (has_eval m3 hl.2.1)
      rw [hxx] at a0
      ev at a0 a1 a2
      have a0 := congrArg BitVec.toNat a0
      have a1 := congrArg BitVec.toNat a1
      have a2 := congrArg BitVec.toNat a2
      rw [nat64 (limbW_lt _ _)] at a0 a1 a2
      rw [nat64 (limbW_lt _ _)] at a1 a2
      exact match i, hi with | 0, _ => a0 | 1, _ => (hz 1).mpr a1 | 2, _ => (hz 2).mpr a2
    rw [ite_eq_left h0] at cont
    exact term_drop C D (by omega) ((regIs_eval hl m4).trans (m48_eval var_eval)) (at_pc hl (beq_iff_eq.mp m0)) hs1 cont

/-- **All terms of block `j + 1`** are added to the delta (2034 to 2164), or a refused allocation. -/
theorem terms_all (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (hL : FilLib c Sr) (hR : ∀ st', BalanceRefused k s0 st' → R st')
    (done : ∀ dv st', DlEnd c bs buf own1 lines d1 js ps fb ft j dv (dts (blksOf bs js) j (sBlk bs js (j + 1)).terms.size) st'.data → st'.pc = Host.addrOf (k + 2164) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ (n t : Nat) (dv : BitVec 64 × Nat) (st : MachineState), n + t = (sBlk bs js (j + 1)).terms.size → t < (sBlk bs js (j + 1)).terms.size → Dl c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv (dts (blksOf bs js) j t) t st.data → st.pc = Host.addrOf (k + 2034) → Reaches s0 st →
      Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro t dv st hn ht; omega
  | succ n ih =>
    intro t dv st hn ht h hpc hs
    have next : ∀ dv st', Dl c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv (addTerm (dts (blksOf bs js) j t) (uT (blksOf bs js) j t)) t st'.data → st'.pc = Host.addrOf (k + 2087) → Reaches s0 st' → Eventually (step1 Host.exe) R st' := by
      intro dv st h hpc hs
      rw [← dts_succ ht] at h
      obtain ⟨ts, ets⟩ : ∃ ts, ts = dts (blksOf bs js) j (t + 1) := ⟨_, rfl⟩
      rw [← ets] at h
      obtain ⟨σ1, hb⟩ := h.win.fil.held.body
      have hA := h.win.fil.held.src S C h.win.range
      rw [show (blksOf bs js).getD (j + 1) default = sBlk bs js (j + 1) from rfl] at hA
      have hle := hA.le
      have hw' := (ProverAsm.Whir.Open.own_live hb.call (List.mem_append_right _ (List.mem_append_right _ (hA.held _ (vb_mem (k := 48) (by omega)))))).2.2.2.1
      simp only at hw'
      obtain ⟨tb, etb⟩ : ∃ tb, tb = T (js.getD (j + 1) 0) := ⟨_, rfl⟩
      rw [← etb] at hw' h hle
      have W : Walk k c _ _ _ _ flT _ _ := walkL (i := 2087) (regs := [(.r14, .var 18)]) (words := [Whir.Rec.Kit.fw 8 (.var 19), Whir.Rec.Kit.fw 272 (.var 20), Whir.Rec.Kit.fw 280 (.var 21), Whir.Rec.Kit.fw 288 (.var 22), Whir.Rec.Kit.fw 192 (.var 23)]) (ret := 0) (vs := [off tb.1 (48 * t), off tb.1 (48 * (sBlk bs js (j + 1)).terms.size), BitVec.ofNat 64 dv.2, dv.1, BitVec.ofNat 64 ts.size, blkPtr buf js (j + 1)]) C.entry C.placed (by have := C.stack; omega) hb hpc ⟨rv h.r14, trivial⟩
        ⟨⟨rfl, by decide, Nat.zero_le _, wv h.stop⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.cap)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.ptr⟩, ⟨rfl, by decide, Nat.zero_le _, wv (wn h.size)⟩, ⟨rfl, by decide, Nat.zero_le _, wv h.b1⟩, trivial⟩
      have e18 : (add48 (.var 18)).eval (flT.envAt k (pG c.m0 [off tb.1 (48 * t), off tb.1 (48 * (sBlk bs js (j + 1)).terms.size), BitVec.ofNat 64 dv.2, dv.1, BitVec.ofNat 64 ts.size, blkPtr buf js (j + 1)]) st.data) = off tb.1 (48 * (t + 1)) := by
        refine (add48_eval var_eval).trans ?_
        rw [BitVec.add_comm]
        exact off_add _ (48 * t) 48
      refine W.go flT_walk hs fun lf st1 hlf hl hs1 ↦ ?_
      simp only [flTLf, regsAre, atStill, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, Bool.and_eq_true] at hlf
      rcases hlf with ⟨⟨⟨l0, l1⟩, l2⟩, l3⟩ | ⟨⟨⟨l0, l1⟩, l2⟩, l3, l4, l5, l6⟩
      · have hn2 := ne_true (has_eval l2 hl.2.1)
        rw [e18, var_eval] at hn2
        have hn2 : t + 1 ≠ (sBlk bs js (j + 1)).terms.size := fun e ↦ hn2 (by rw [e]; rfl)
        obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
        have hK : Dl c bs buf own1 lines d1 js ps fb ft j tb.1 dv ts (t + 1) st1.data :=
          ⟨h.win.keep b1 ⟨t1.fr, t1.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide), h.terms.move (Eqs.moved (t1.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) h.le))), h.le, h.ok, t1.fw h.cap rfl (by decide), t1.fw h.ptr rfl (by decide), t1.fw h.size rfl (by decide),
            t1.fw h.stop rfl (by decide), t1.fw h.b1 rfl (by decide), t1.fw h.b0 rfl (by decide), (r1 _ (by simp)).trans h.rbx, (r1 _ (by simp)).trans h.r13, (regIs_eval hl l3).trans e18⟩
        rw [ets, etb] at hK
        exact ih (t + 1) dv st1 (by omega) (by omega) hK (at_pc hl (beq_iff_eq.mp l0)) hs1
      · have hn2 := ne_false (has_eval l2 hl.2.1)
        rw [e18, var_eval] at hn2
        have hn2 : t + 1 = (sBlk bs js (j + 1)).terms.size := by
          have hn2 : BitVec.ofNat 64 (48 * (t + 1)) = BitVec.ofNat 64 (48 * (sBlk bs js (j + 1)).terms.size) := BitVec.add_right_inj _ |>.mp hn2
          have hn2 := congrArg BitVec.toNat hn2
          rw [nat64 (by omega), nat64 (by omega)] at hn2
          omega
        obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
        refine done dv st1 ?_ (at_pc hl (beq_iff_eq.mp l0)) hs1
        rw [← hn2, ← ets]
        exact ⟨h.win.keep b1 ⟨t1.fr, t1.own.sub (sub_X _)⟩ (by decide) (by decide) (by decide) (by decide), h.terms.move (Eqs.moved (t1.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) h.le))), h.le, h.ok, t1.fw h.b0 rfl (by decide), (regIs_eval hl l3).trans var_eval,
          (regIs_eval hl l4).trans var_eval, (regIs_eval hl l5).trans var_eval, (regIs_eval hl l6).trans var_eval⟩
    refine term_read C S h ht hpc hs (fun w0 w8 w16 st' K hn p s ↦ term_push C hL K p s hR ?_) (fun w0 w8 w16 e st' he K hc h1 h2 p s ↦ term_hit C K he hc h1 h2 p s (next dv))
    rw [← addTerm_push hn]
    exact next

end

#guard_axioms terms_all

end

end ProverAsm.Bus.X64.Balance.CutState
