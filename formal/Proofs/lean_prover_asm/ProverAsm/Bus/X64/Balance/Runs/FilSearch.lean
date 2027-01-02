module

public import ProverAsm.Bus.X64.Balance.Runs.FilCopy
import ProverAsm.Bus.X64.Balance.Runs.Levels
import ProverAsm.Bus.X64.LayoutOf.DyingNext.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The search for a term's source in `leaf::prove_balance` (directives 2034 to 2064, or to 2125)

`Cand`: the term `u` of block `j + 1` is in the registers and the frame. `term_read`: to it from `Dl` (2034), and the search over the delta's terms: no entry has the source of `u` (2064), or the first one that has it is at RCX (2125).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.Rows ProverAsm.Contract.Sort
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Model.Bus.Leaves (LeafBlock Term Source)
open ProverAsm.Bus.X64.Balance.Steps (limbW limbW_lt filledOf SrcW tagOf srcW_tag tag_of_srcW e_usize uT)

/-- The values at the ghosts of a walk. -/
local macro "ev" l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [Sym.eval, env_vars, pG_18, pG_19, pG_20, pG_21, pG_22, pG_23, pG_24, pG_25, pG_26, pG_27, pG_28, pG_29, pG_30, pG_31, pG_32, pG_33, pG_34, pG_35, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq] $(l)?)

@[expose] public section

/-- **A term to add** (directives 2064 and 2125): the delta is as at `Dl`, and the term `u` is in the registers and the frame. -/
structure Cand [Kraken.Labels] (c : Call) (bs : List LeafBlock) (buf : BitVec 64 × Nat) (own1 : List (BitVec 64 × Nat)) (lines : Nat → BitVec 64 × Nat) (d1 : MachineData) (js : List Nat) (ps fb : BitVec 64 × Nat) (ft : Nat → BitVec 64 × Nat) (j : Nat) (tp : BitVec 64) (dv : BitVec 64 × Nat)
    (ts : Array Term) (t : Nat) (w0 w8 w16 : BitVec 64) (u : Term) (m : MachineData) : Prop where
  dl : Dl c bs buf own1 lines d1 js ps fb ft j tp dv ts t m
  src : SrcW w0 w8 w16 u.1
  r12 : reg m .r12 = w0
  r15 : reg m .r15 = w8
  rbp : reg m .rbp = w16
  l0 : FW c m 32 (limbW u.2 0)
  l1 : FW c m 64 (limbW u.2 1)
  l2 : FW c m 16 (limbW u.2 2)

/-- The tag that the loop at `i` looks for. -/
def tagI (i : Nat) : Nat := if i = 2102 then 0 else if i = 2118 then 1 else 2

/-- A delta's state again, after code that left its frame words. -/
def dlClear (L : List (Nat × Nat)) : Bool := clear L 96 8 && clear L 160 8 && clear L 2080 24 && clear L 104 8 && clear L 608 8 && clear L 8 8 && clear L 192 8 && clear L 232 8

end

public section

section
variable {d : DataMem} {a : BitVec 64}

/-- **The words of a term in memory.** -/
theorem term_words {t : Term} (h : TermAt d a t) (hm : Mapped d a 48) : ∃ w0 w8 w16 : BitVec 64, SrcW w0 w8 w16 t.1 ∧ WordAt d a 8 w0.toNat ∧ WordAt d (off a 8) 8 w8.toNat ∧ WordAt d (off a 16) 8 w16.toNat ∧
    WordAt d (off a 24) 8 (BitVec.ofNat 64 (limbW t.2 0)).toNat ∧ WordAt d (off a 32) 8 (BitVec.ofNat 64 (limbW t.2 1)).toNat ∧ WordAt d (off a 40) 8 (BitVec.ofNat 64 (limbW t.2 2)).toNat := by
  have w : ∀ o, o + 8 ≤ 48 → WordAt d (off a o) 8 (BitVec.ofNat 64 (wordOf d (off a o) 8)).toNat := fun o ho ↦ by
    refine ⟨fun i hi ↦ ?_, (nat64 (Nat.lt_of_lt_of_eq (ProverAsm.Runtime.wordOf_lt_pow d (off a o) 8) (by decide))).symm⟩
    have := hm (o + i) (by omega)
    rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this
  have l : ∀ i < 3, WordAt d (off a (24 + 8 * i)) 8 (BitVec.ofNat 64 (limbW t.2 i)).toNat := fun i hi ↦ by
    have := e_usize h.2 hi
    rw [off_add] at this
    exact un this
  have w0 := w 0 (by decide)
  rw [off_zero] at w0
  have e : ∀ {x : BitVec 64} {v : Nat}, UsizeAt d x v → BitVec.ofNat 64 (wordOf d x 8) = BitVec.ofNat 64 v ∧ v < 2 ^ 64 := fun {x v} h ↦ by rw [usize_word h]; exact ⟨rfl, usize_word h ▸ Nat.lt_of_lt_of_eq (ProverAsm.Runtime.wordOf_lt_pow d x 8) (by decide)⟩
  refine ⟨_, _, _, ?_, w0, w 8 (by decide), w 16 (by decide), l 0 (by decide), l 1 (by decide), l 2 (by decide)⟩
  have h1 := h.1
  generalize t.1 = s' at h1 ⊢
  rcases s' with x | ⟨x, y⟩ | _
  · exact ⟨(e h1.1).1, (e h1.2).1, (e h1.2).2⟩
  · exact ⟨(e h1.1).1, (e h1.2.1).1, (e h1.2.2).1, (e h1.2.1).2, (e h1.2.2).2⟩
  · exact (e h1).1

/-- Two terms of one source have the same words. -/
theorem srcW_fun {t a b t' a' b' : BitVec 64} {s : Source} (h : SrcW t a b s) (h' : SrcW t' a' b' s) : t = t' ∧ (tagOf s < 2 → a = a') ∧ (tagOf s = 1 → b = b') := by
  rcases s with x | ⟨x, y⟩ | _ <;> simp only [SrcW] at h h' <;> simp only [tagOf]
  · exact ⟨h.1.trans h'.1.symm, fun _ ↦ h.2.1.trans h'.2.1.symm, fun h ↦ absurd h (by decide)⟩
  · exact ⟨h.1.trans h'.1.symm, fun _ ↦ h.2.1.trans h'.2.1.symm, fun _ ↦ h.2.2.1.trans h'.2.2.1.symm⟩
  · exact ⟨h.trans h'.symm, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩

/-- Two terms with the same words have one source. -/
theorem srcW_inj {t a b t' a' b' : BitVec 64} {s s' : Source} (h : SrcW t a b s) (h' : SrcW t' a' b' s') (h0 : t = t') (h1 : tagOf s < 2 → a = a') (h2 : tagOf s = 1 → b = b') : s = s' := by
  have hn : ∀ {x y : Nat}, x < 2 ^ 64 → y < 2 ^ 64 → BitVec.ofNat 64 x = BitVec.ofNat 64 y → x = y := fun hx hy e ↦ by
    have := congrArg BitVec.toNat e
    rwa [nat64 hx, nat64 hy] at this
  rcases s with x | ⟨x, y⟩ | _ <;> rcases s' with x' | ⟨x', y'⟩ | _ <;> simp only [SrcW] at h h' <;> simp only [tagOf] at h1 h2
  · rw [hn h.2.2 h'.2.2 (h.2.1.symm.trans ((h1 (by decide)).trans h'.2.1))]
  · exact absurd (h.1.symm.trans (h0.trans h'.1)) (by decide)
  · exact absurd (h.1.symm.trans (h0.trans h')) (by decide)
  · exact absurd (h.1.symm.trans (h0.trans h'.1)) (by decide)
  · rw [hn h.2.2.2.1 h'.2.2.2.1 (h.2.1.symm.trans ((h1 (by decide)).trans h'.2.1)), hn h.2.2.2.2 h'.2.2.2.2 (h.2.2.1.symm.trans ((h2 trivial).trans h'.2.2.1))]
  · exact absurd (h.1.symm.trans (h0.trans h')) (by decide)
  · exact absurd (h.symm.trans (h0.trans h'.1)) (by decide)
  · exact absurd (h.symm.trans (h0.trans h'.1)) (by decide)
  · rfl

theorem lowC_eval [Host] {env : Env} {v : Sym} {w : BitVec 64} {n : Nat} (h : v.eval env = w) (hw : w = BitVec.ofNat 64 0 ∨ w = BitVec.ofNat 64 1 ∨ w = BitVec.ofNat 64 2) (hn : n = 1 ∨ n = 2) : (lowC v n).eval env = decide (w = BitVec.ofNat 64 n) := by
  simp only [lowC, SBool.eval, Sym.eval, h]
  rcases hw with rfl | rfl | rfl <;> rcases hn with rfl | rfl <;> decide

theorem not_eval_true [Host] {env : Env} {b : SBool} (h : (SBool.not b).eval env = true) : b.eval env = false := by simpa only [SBool.eval, Bool.not_eq_true'] using h
theorem not_eval_false [Host] {env : Env} {b : SBool} (h : (SBool.not b).eval env = false) : b.eval env = true := by simpa only [SBool.eval, Bool.not_eq_false'] using h

/-- **What a hit and a miss of the loop at `i` say** of the entry's source `s` and the term's `s'`. -/
theorem hit_iff [Host] {i : Nat} (hi : i = 2102 ∨ i = 2118 ∨ i = 2057) {env : Env} {w0 w8 w16 t a b : BitVec 64} {s s' : Source} (h25 : (Sym.var 25).eval env = w0) (h26 : (Sym.var 26).eval env = w8) (h27 : (Sym.var 27).eval env = w16) (h23 : (Sym.var 23).eval env = a) (h24 : (Sym.var 24).eval env = b)
    (hs : SrcW w0 w8 w16 s) (hs' : SrcW t a b s') (ht : tagOf s' = tagI i) {lf : Leaf} (hc : CondsOk env lf.conds) : (hitLf i lf = true → s' = s) ∧ (missLf i lf = true → s ≠ s') := by
  have hw := srcW_tag hs
  have hw' := srcW_tag hs'
  have tg : ∀ {τ : Nat}, τ < 3 → t = BitVec.ofNat 64 τ → tagOf s' = τ := fun h e ↦ tag_of_srcW hs' e h
  rcases hi with rfl | rfl | rfl
  · have ht : tagOf s' = 0 := ht
    have t0 : t = BitVec.ofNat 64 0 := by
      rcases hw' with e | e | e
      · exact e
      · exact absurd ((tg (by decide) e).symm.trans ht) (by decide)
      · exact absurd ((tg (by decide) e).symm.trans ht) (by decide)
    constructor
    · intro h
      simp only [hitLf, Bool.and_eq_true] at h
      have e0 := ne_false (has_eval h.1 hc)
      have e1 := ne_false (has_eval h.2 hc)
      rw [h25] at e0
      rw [h26, h23] at e1
      simp only [Sym.eval] at e0
      exact srcW_inj hs' hs (t0.trans e0.symm) (fun _ ↦ e1.symm) (fun h ↦ absurd (ht.symm.trans h) (by decide))
    · intro h e
      have f := srcW_fun hs (e ▸ hs')
      simp only [missLf, Bool.or_eq_true] at h
      rcases h with h | h
      · have := ne_true (has_eval h hc)
        rw [h25] at this
        exact this ((f.1.trans t0).trans (by simp only [Sym.eval]))
      · have := ne_true (has_eval h hc)
        rw [h26, h23] at this
        exact this (f.2.1 (by rw [e, ht]; decide))
  · have ht : tagOf s' = 1 := ht
    have t0 : t = BitVec.ofNat 64 1 := by
      rcases hw' with e | e | e
      · exact absurd ((tg (by decide) e).symm.trans ht) (by decide)
      · exact e
      · exact absurd ((tg (by decide) e).symm.trans ht) (by decide)
    have lc := lowC_eval (n := 1) h25 hw (.inl rfl)
    constructor
    · intro h
      simp only [hitLf, Bool.and_eq_true] at h
      have e0 := lc.symm.trans (not_eval_false (has_eval h.1.1 hc))
      have e1 := ne_false (has_eval h.1.2 hc)
      have e2 := ne_false (has_eval h.2 hc)
      rw [h26, h23] at e1
      rw [h27, h24] at e2
      exact srcW_inj hs' hs (t0.trans (of_decide_eq_true e0).symm) (fun _ ↦ e1.symm) (fun _ ↦ e2.symm)
    · intro h e
      have f := srcW_fun hs (e ▸ hs')
      simp only [missLf, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact of_decide_eq_false (lc.symm.trans (not_eval_true (has_eval h hc))) (f.1.trans t0)
      · have := ne_true (has_eval h hc)
        rw [h26, h23] at this
        exact this (f.2.1 (by rw [e, ht]; decide))
      · have := ne_true (has_eval h hc)
        rw [h27, h24] at this
        exact this (f.2.2 (by rw [e, ht]))
  · have ht : tagOf s' = 2 := ht
    have t0 : t = BitVec.ofNat 64 2 := by
      rcases hw' with e | e | e
      · exact absurd ((tg (by decide) e).symm.trans ht) (by decide)
      · exact absurd ((tg (by decide) e).symm.trans ht) (by decide)
      · exact e
    have lc := lowC_eval (n := 2) h25 hw (.inr rfl)
    constructor
    · intro h
      simp only [hitLf] at h
      have e0 := (lc.symm.trans (has_eval h hc))
      exact srcW_inj hs' hs (t0.trans (of_decide_eq_true e0).symm) (fun h ↦ absurd h (by rw [ht]; decide)) (fun h ↦ absurd h (by rw [ht]; decide))
    · intro h e
      have f := srcW_fun hs (e ▸ hs')
      simp only [missLf] at h
      exact of_decide_eq_false (lc.symm.trans (has_eval h hc)) (f.1.trans t0)

end

section
variable [Host] {k Sr : Nat} {c : Call} {bs : List LeafBlock} {buf ps fb dv dv' : BitVec 64 × Nat} {T ft : Nat → BitVec 64 × Nat} {own own1 : List (BitVec 64 × Nat)} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat} {d1 m m' : MachineData} {σ' : RtState} {js : List Nat} {j : Nat} {tp : BitVec 64} {ts ts' : Array Term}
  {R : MachineState → Prop}

omit [Host] in
theorem mapped_sub {d : DataMem} {p : BitVec 64} {n o n' : Nat} (h : Mapped d p n) (ho : o + n' ≤ n) : Mapped d (off p o) n' := fun i hi ↦ by
  have := h (o + i) (by omega)
  rwa [BitVec.ofNat_add, ← BitVec.add_assoc] at this

/-- **A delta's state after a change** of its terms, its buffer, or neither. -/
theorem Dl.step {t : Nat} {L : List (Nat × Nat)} (h : Dl c bs buf own1 lines d1 js ps fb ft j tp dv ts t m) (hb : Body c σ' lines (vb 48 dv' ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) 0 m')
    (hs : Stay c L ((balancePs c.m0, 288) :: (lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1))) m m') (hc : dlClear L = true) (hL : (L.all fun r ↦ Nat.ble r.2 r.1 || gcL.any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true)
    (ht : TermsIn m'.dmem dv'.1 ts') (hl : ts'.size ≤ dv'.2) (ho : dv'.1 ≠ 0 ∧ dv'.1.toNat % 8 = 0) (w1 : FW c m' 272 dv'.2) (w2 : FW c m' 280 dv'.1.toNat) (w3 : FW c m' 288 ts'.size) (ebx : reg m' .rbx = dv'.1) (e13 : reg m' .r13 = BitVec.ofNat 64 ts'.size) (e14 : reg m' .r14 = reg m .r14) :
    Dl c bs buf own1 lines d1 js ps fb ft j tp dv' ts' t m' := by
  simp only [dlClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := hc
  exact ⟨h.win.keep hb hs (by simp only [Bool.and_eq_true]; exact ⟨c1, c2⟩) c3 (by simp only [Bool.and_eq_true]; exact ⟨c4, c5⟩) hL, ht, hl, ho, w1, w2, w3, hs.fw h.stop c6 (by decide), hs.fw h.b1 c7 (by decide), hs.fw h.b0 c8 (by decide), ebx, e13, e14.trans h.r14⟩

/-- **The search** in the loop at `i`, from entry `e`. -/
theorem term_search {i N : Nat} {p a b tag : BitVec 64} {u : Source} (C : GrpCtx k Sr c bs buf own1 d1 s0) (hi : i = 2102 ∨ i = 2118 ∨ i = 2057) (hd : (p, 48 * N) ∈ own) (hN : ts.size ≤ N) (ht : TermsIn m.dmem p ts) (hs' : SrcW tag a b u) (hτ : tagOf u = tagI i)
    (none : ∀ st', st'.pc = Host.addrOf (k + 2064) → Body c σ' lines own 0 st'.data → Stay c [] ((balancePs c.m0, 288) :: own) m st'.data → (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg m r) → (∀ e (h : e < ts.size), ts[e].1 ≠ u) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (found : ∀ e st' (h : e < ts.size), st'.pc = Host.addrOf (k + 2125) → Body c σ' lines own 0 st'.data → Stay c [] ((balancePs c.m0, 288) :: own) m st'.data → (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st'.data r = reg m r) → reg st'.data .rcx = BitVec.ofNat 64 e → ts[e].1 = u → (∀ e' (h' : e' < e), ts[e'].1 ≠ u) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') :
    ∀ (n e : Nat) (st : MachineState) (_ : n = ts.size - e) (_ : e < ts.size), st.pc = Host.addrOf (k + i) → Body c σ' lines own 0 st.data → Stay c [] ((balancePs c.m0, 288) :: own) m st.data → (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st.data r = reg m r) →
      reg st.data .rbx = p → reg st.data .rdx = BitVec.ofNat 64 (48 * e) → reg st.data .rcx = BitVec.ofNat 64 e → reg st.data .rax = BitVec.ofNat 64 (48 * ts.size) → reg st.data .r15 = a → reg st.data .rbp = b → (∀ e' (h' : e' < e), ts[e'].1 ≠ u) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => intro e st hn he; omega
  | succ n ih =>
    intro e st hn he hpc hb hs hr ebx edx ecx eax e15 ebp hm hs0
    have hlive := ProverAsm.Whir.Open.own_live hb.call hd
    have hlt := hlive.2.2.2.1
    simp only at hlt
    have hmap : Mapped st.data.dmem (off p (48 * e)) 48 := mapped_sub hlive.1 (by simp only; omega)
    have hte : TermAt st.data.dmem (off p (48 * e)) ts[e] := (TermsIn.move ht (Eqs.moved (hs.held (.inr ⟨_, List.mem_cons_of_mem _ hd, rfl, by simp only; omega⟩)))) e he
    obtain ⟨w0, w8, w16, hsw, z0, z8, z16, -⟩ := term_words hte hmap
    have W : Walk k c _ _ _ _ (flN i) _ _ := walkR (i := i) (rsN := [(18, 48)]) (regs := [(.rbx, .var 19), (.rdx, .var 20), (.rcx, .var 21), (.rax, .var 22), (.r15, .var 23), (.rbp, .var 24)]) (words := [⟨1, 0, 8, .var 25⟩, ⟨1, 8, 8, .var 26⟩, ⟨1, 16, 8, .var 27⟩]) (ret := 0) (al := [(.bin .add .W64 (.var 19) (.var 20), 1, 0)]) (os := []) (vs := [off p (48 * e), p, BitVec.ofNat 64 (48 * e), BitVec.ofNat 64 e, BitVec.ofNat 64 (48 * ts.size), a, b, w0, w8, w16]) C.entry C.placed (by have := C.stack; omega) hb hpc (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨Nat.zero_lt_succ 47, _, hd, 48 * e, rfl, show 48 * e + 48 ≤ 48 * N by omega⟩) (List.pairwise_singleton _ _)
      ⟨rv ebx, rv edx, rv ecx, rv eax, rv e15, rv ebp, trivial⟩ ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv (by rw [show adr c _ 1 0 = off p (48 * e) from off_zero _]; exact z0)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z8⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z16⟩, trivial⟩ (fun q hq ↦ by
        obtain rfl := List.mem_singleton.mp hq
        ev
        exact (BitVec.add_zero _).symm) (fun _ h ↦ absurd h List.not_mem_nil)
    have hok : walkOk flCuts (flN i) (flNLf i) = true := by
      rcases hi with rfl | rfl | rfl
      · exact flN_walk0
      · exact flN_walk1
      · exact flN_walk2
    refine W.go hok hs0 fun lf st1 hlf hl hs1 ↦ ?_
    simp only [flNLf, regsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
    obtain ⟨⟨l1, x1, x2, x3, x4⟩, hlf⟩ := hlf
    obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
    have x1 := (regIs_eval hl x1).trans var_eval
    have x2 := (regIs_eval hl x2).trans var_eval
    have x3 := (regIs_eval hl x3).trans var_eval
    have x4 := (regIs_eval hl x4).trans var_eval
    have hs2 := hs.more t1 (fun _ h ↦ h) (by decide)
    have hr2 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg m r := fun r h ↦ by
      refine Eq.trans ?_ (hr r h)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact x1.trans ebx.symm
      · exact x2.trans ebp.symm
      · exact r1 _ (by simp)
      · exact r1 _ (by simp)
      · exact r1 _ (by simp)
      · exact x3.trans e15.symm
    have hh := hit_iff hi (lf := lf) (env := (flN i).envAt k (pG c.m0 [off p (48 * e), p, BitVec.ofNat 64 (48 * e), BitVec.ofNat 64 e, BitVec.ofNat 64 (48 * ts.size), a, b, w0, w8, w16]) st.data) var_eval var_eval var_eval var_eval var_eval hsw hs' hτ hl.2.1
    have e22 : (Sym.var 22).eval ((flN i).envAt k (pG c.m0 [off p (48 * e), p, BitVec.ofNat 64 (48 * e), BitVec.ofNat 64 e, BitVec.ofNat 64 (48 * ts.size), a, b, w0, w8, w16]) st.data) = BitVec.ofNat 64 (48 * ts.size) := var_eval
    have e20 : (add48 (.var 20)).eval ((flN i).envAt k (pG c.m0 [off p (48 * e), p, BitVec.ofNat 64 (48 * e), BitVec.ofNat 64 e, BitVec.ofNat 64 (48 * ts.size), a, b, w0, w8, w16]) st.data) = BitVec.ofNat 64 (48 * (e + 1)) := by
      refine (add48_eval var_eval).trans ?_
      show BitVec.ofNat 64 48 + BitVec.ofNat 64 (48 * e) = _
      rw [← BitVec.ofNat_add]
      congr 1
      omega
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
    rcases hlf with ⟨⟨m1, m2⟩, m3⟩ | ⟨m2, ⟨m1, m3⟩ | ⟨⟨m1, m3⟩, m4, m5⟩⟩
    · exact found e st1 he (at_pc hl (beq_iff_eq.mp m1)) b1 hs2 hr2 ((regIs_eval hl m3).trans var_eval) (hh.1 m2).symm hm hs1
    · have hlast : (Sym.var 22).eval _ = (add48 (.var 20)).eval _ := m3.elim (fun h ↦ eq_true (has_eval h hl.2.1)) fun h ↦ ne_false (has_eval h hl.2.1)
      rw [e22, e20] at hlast
      have hlast := congrArg BitVec.toNat hlast
      rw [nat64 (by omega), nat64 (by omega)] at hlast
      refine none st1 (at_pc hl (beq_iff_eq.mp m1)) b1 hs2 hr2 (fun e' he' ↦ ?_) hs1
      rcases Nat.lt_or_ge e' e with h | h
      · exact hm e' h
      · obtain rfl : e' = e := by omega
        exact hh.2 m2
    · have hlast : (Sym.var 22).eval _ ≠ (add48 (.var 20)).eval _ := m3.elim (fun h ↦ eq_false (has_eval h hl.2.1)) fun h ↦ ne_true (has_eval h hl.2.1)
      rw [e22, e20] at hlast
      have he1 : e + 1 < ts.size := Nat.lt_of_le_of_ne he fun h ↦ hlast (by rw [h])
      refine ih (e + 1) st1 (by omega) he1 (at_pc hl (beq_iff_eq.mp m1)) b1 hs2 hr2 x1 ((regIs_eval hl m5).trans e20) ((regIs_eval hl m4).trans (add1_nat var_eval)) x4 x3 x2 (fun e' he' ↦ ?_) hs1
      rcases Nat.lt_or_ge e' e with h | h
      · exact hm e' h
      · obtain rfl : e' = e := by omega
        exact hh.2 m2

/-- A candidate's state after code that left all it speaks of. -/
theorem Cand.keep {t : Nat} {w0 w8 w16 : BitVec 64} {u : Term} (h : Cand c bs buf own1 lines d1 js ps fb ft j tp dv ts t w0 w8 w16 u m) (hb : Body c σ' lines (vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) 0 m')
    (hs : Stay c [] ((balancePs c.m0, 288) :: (vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1))) m m') (hr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg m' r = reg m r) : Cand c bs buf own1 lines d1 js ps fb ft j tp dv ts t w0 w8 w16 u m' where
  dl := h.dl.step hb ⟨hs.fr, hs.own.sub (sub_X _)⟩ (by decide) (by decide) (h.dl.terms.move (Eqs.moved (hs.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) h.dl.le)))) h.dl.le h.dl.ok
    (hs.fw h.dl.cap rfl (by decide)) (hs.fw h.dl.ptr rfl (by decide)) (hs.fw h.dl.size rfl (by decide)) ((hr _ (by simp)).trans h.dl.rbx) ((hr _ (by simp)).trans h.dl.r13) (hr _ (by simp))
  src := h.src
  r12 := (hr _ (by simp)).trans h.r12
  r15 := (hr _ (by simp)).trans h.r15
  rbp := (hr _ (by simp)).trans h.rbp
  l0 := hs.fw h.l0 rfl (by decide)
  l1 := hs.fw h.l1 rfl (by decide)
  l2 := hs.fw h.l2 rfl (by decide)

/-- **The term `t` of block `j + 1` is read and its source searched** (2034 to 2064, or to 2125). -/
theorem term_read {t : Nat} (C : GrpCtx k Sr c bs buf own1 d1 s0) (S : Src bs buf T own1 d1) (h : Dl c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv ts t st.data) (ht : t < (sBlk bs js (j + 1)).terms.size) (hpc : st.pc = Host.addrOf (k + 2034)) (hs : Reaches s0 st)
    (none : ∀ w0 w8 w16 st', Cand c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv ts t w0 w8 w16 (uT (blksOf bs js) j t) st'.data → (∀ e (h : e < ts.size), ts[e].1 ≠ (uT (blksOf bs js) j t).1) → st'.pc = Host.addrOf (k + 2064) → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    (found : ∀ w0 w8 w16 e st' (h : e < ts.size), Cand c bs buf own1 lines d1 js ps fb ft j (T (js.getD (j + 1) 0)).1 dv ts t w0 w8 w16 (uT (blksOf bs js) j t) st'.data → reg st'.data .rcx = BitVec.ofNat 64 e → ts[e].1 = (uT (blksOf bs js) j t).1 → (∀ e' (h' : e' < e), ts[e'].1 ≠ (uT (blksOf bs js) j t).1) →
      st'.pc = Host.addrOf (k + 2125) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hE := C.entry
  have hS := C.stack
  have hj := h.win.range
  obtain ⟨σ1, hb⟩ := h.win.fil.held.body
  have hA := h.win.fil.held.src S C hj
  rw [show (blksOf bs js).getD (j + 1) default = sBlk bs js (j + 1) from rfl] at hA
  obtain ⟨u, eu⟩ : ∃ u, u = uT (blksOf bs js) j t := ⟨_, rfl⟩
  have eu' : (sBlk bs js (j + 1)).terms[t] = u := by rw [eu, uT, ← getD_term ht]; rfl
  rw [← eu] at none found
  obtain ⟨tb, etb⟩ : ∃ tb, tb = T (js.getD (j + 1) 0) := ⟨_, rfl⟩
  rw [← etb] at hA none found h
  have hle := hA.le
  have htm : (tb.1, 48 * tb.2) ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := List.mem_append_right _ (List.mem_append_right _ (hA.held _ (vb_mem (by omega))))
  have hte : TermAt st.data.dmem (off tb.1 (48 * t)) u := eu' ▸ hA.at_.1.2 t ht
  obtain ⟨w0, w8, w16, hsw, z0, z8, z16, z24, z32, z40⟩ := term_words hte (mapped_sub (ProverAsm.Whir.Open.own_live hb.call htm).1 (by simp only; omega))
  have W : Walk k c _ _ _ _ flM _ _ := walkR (i := 2034) (rsN := [(18, 48)]) (regs := [(.r14, .ptr 1 0), (.r13, .var 19)]) (words := [⟨1, 0, 8, .var 20⟩, ⟨1, 8, 8, .var 21⟩, ⟨1, 16, 8, .var 22⟩, ⟨1, 24, 8, .var 23⟩, ⟨1, 32, 8, .var 24⟩, ⟨1, 40, 8, .var 25⟩]) (ret := 0) (al := []) (os := []) (vs := [off tb.1 (48 * t), BitVec.ofNat 64 ts.size, w0, w8, w16, BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2)]) hE C.placed (by omega) hb hpc
    (fun r hr ↦ by obtain rfl := List.mem_singleton.mp hr; exact ⟨Nat.zero_lt_succ 47, _, htm, 48 * t, rfl, show 48 * t + 48 ≤ 48 * tb.2 by omega⟩) (List.pairwise_singleton _ _)
    ⟨h.r14.trans (BitVec.add_zero _).symm, rv h.r13, trivial⟩ ⟨⟨rfl, by decide, (by decide : 1 ≤ 1), wv (by rw [show adr c _ 1 0 = off tb.1 (48 * t) from off_zero _]; exact z0)⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z8⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z16⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z24⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z32⟩, ⟨rfl, by decide, (by decide : 1 ≤ 1), wv z40⟩, trivial⟩ (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil)
  obtain ⟨g, eg⟩ : ∃ g, g = pG c.m0 [off tb.1 (48 * t), BitVec.ofNat 64 ts.size, w0, w8, w16, BitVec.ofNat 64 (limbW u.2 0), BitVec.ofNat 64 (limbW u.2 1), BitVec.ofNat 64 (limbW u.2 2)] := ⟨_, rfl⟩
  have e19 : (Sym.var 19).eval (flM.envAt k g st.data) = BitVec.ofNat 64 ts.size := by rw [eg]; exact var_eval
  have e20 : (Sym.var 20).eval (flM.envAt k g st.data) = w0 := by rw [eg]; exact var_eval
  rw [← eg] at W
  refine W.go flM_walk hs fun lf st1 hlf hl hs1 ↦ ?_
  simp only [flMLf, regsAre, frsAre, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hlf
  obtain ⟨⟨⟨l1, x1, x2, x3, x4, x5⟩, f1, f2, f3⟩, hlf⟩ := hlf
  obtain ⟨b1, t1, r1⟩ := W.still hl l1 (by decide)
  have f1 := W.word hl f1 (by decide) (Nat.zero_le _)
  have f2 := W.word hl f2 (by decide) (Nat.zero_le _)
  have f3 := W.word hl f3 (by decide) (Nat.zero_le _)
  rw [var_eval, eg] at f1 f2 f3
  have hlb : ∀ i, limbW u.2 i < 2 ^ 64 := fun i ↦ limbW_lt _ _
  have hN : ts.size < 2 ^ 58 ∧ (0 < ts.size → (dv.1, 48 * dv.2) ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1)) := by
    by_cases h0 : ts.size = 0
    · exact ⟨by omega, fun h ↦ absurd h (by omega)⟩
    · have hle := h.le
      have hm : (dv.1, 48 * dv.2) ∈ vb 48 dv ++ lbBlocks fb ft ((filledOf (blksOf bs js)).take (j + 1)).length ++ (vb 8 ps ++ own1) := List.mem_append_left _ (List.mem_append_left _ (vb_mem (by omega)))
      have := (ProverAsm.Whir.Open.own_live hb.call hm).2.2.2.1
      simp only at this
      exact ⟨by omega, fun _ ↦ hm⟩
  have K : Cand c bs buf own1 lines d1 js ps fb ft j tb.1 dv ts t w0 w8 w16 u st1.data := by
    refine ⟨h.step b1 ⟨t1.fr, t1.own.sub (sub_X _)⟩ (by decide) (by decide) (h.terms.move (Eqs.moved (t1.held (held_vb (b := dv) (n := 48) (fun x hx ↦ List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hx))) h.le)))) h.le h.ok
      (t1.fw h.cap (by decide) (by decide)) (t1.fw h.ptr (by decide) (by decide)) (t1.fw h.size (by decide) (by decide)) ((r1 _ (by simp)).trans h.rbx) ?_ ?_, hsw, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (regIs_eval hl x4).trans e19
    · rw [regIs_eval hl x5, W.ptr0 (i := 0), h.r14]
      rfl
    · exact (regIs_eval hl x1).trans (var_eval.trans (by rw [eg]; rfl))
    · exact (regIs_eval hl x2).trans (var_eval.trans (by rw [eg]; rfl))
    · exact (regIs_eval hl x3).trans (var_eval.trans (by rw [eg]; rfl))
    · exact uwF f1 (hlb _)
    · exact uwF f2 (hlb _)
    · exact uwF f3 (hlb _)
  have hr0 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], reg st1.data r = reg st1.data r := fun _ _ ↦ rfl
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hlf
  have go : ∀ i, i = 2102 ∨ i = 2118 ∨ i = 2057 → tagOf u.1 = tagI i → (tested (.var 19) true lf = true) → regIs lf .rcx (.lit 0) = true → regIs lf .rdx (.lit 0) = true → regIs lf .rax (x48 (.var 19)) = true → lf.stop = .at i → Eventually (step1 Host.exe) R st1 := by
    intro i hi hτ y0 y1 y2 y3 hst
    have hz := of_decide_eq_true (tested_eval y0 hl.2.1)
    rw [e19] at hz
    have hz : 0 < ts.size := Nat.pos_of_ne_zero fun e ↦ hz (congrArg (BitVec.ofNat 64) e)
    refine term_search C hi (hN.2 hz) h.le K.dl.terms hsw hτ
      (fun st' p b2 t2 r2 hn s2 ↦ none w0 w8 w16 st' (K.keep b2 t2 r2) hn p s2) (fun e st' he p b2 t2 r2 hc hn hm s2 ↦ found w0 w8 w16 e st' he (K.keep b2 t2 r2) hc hn hm p s2)
      _ 0 st1 rfl hz (at_pc hl hst) b1 ⟨fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl⟩ hr0 K.dl.rbx ((regIs_eval hl y2).trans (by simp only [Sym.eval])) ((regIs_eval hl y1).trans (by simp only [Sym.eval])) ((regIs_eval hl y3).trans (x48_eval e19)) K.r15 K.rbp (fun e' h' ↦ absurd h' (Nat.not_lt_zero _)) hs1
  rcases hlf with ⟨m1, m2⟩ | ⟨⟨m0, y1, y2, y3⟩, (⟨m1, m2⟩ | ⟨m1, m2⟩) | ⟨m1, m2⟩⟩
  · refine none w0 w8 w16 st1 K ?_ (at_pc hl (beq_iff_eq.mp m1)) hs1
    rcases m2 with m2 | ⟨⟨m2, m3⟩, m4⟩
    · have hz := of_decide_eq_false (tested_eval m2 hl.2.1)
      rw [e19] at hz
      have hz := congrArg BitVec.toNat (not_not.mp hz)
      rw [nat64 (by omega)] at hz
      have hz : ts.size = 0 := hz
      exact fun e he ↦ absurd he (by omega)
    · have m2 := of_decide_eq_true (tested_eval m2 hl.2.1)
      have m3 := eq_false (has_eval m3 hl.2.1)
      have m4 := ne_true (has_eval m4 hl.2.1)
      rw [e20] at m2 m3 m4
      rcases srcW_tag hsw with e | e | e
      · exact absurd e m2
      · exact absurd e m3
      · exact absurd e m4
  · have m2 := not_not.mp (of_decide_eq_false (tested_eval m2 hl.2.1))
    rw [e20] at m2
    exact go 2102 (.inl rfl) (tag_of_srcW hsw (τ := 0) m2 (by decide)) m0 y1 y2 y3 (beq_iff_eq.mp m1)
  · have m2 := eq_true (has_eval m2 hl.2.1)
    rw [e20] at m2
    exact go 2118 (.inr (.inl rfl)) (tag_of_srcW hsw (τ := 1) m2 (by decide)) m0 y1 y2 y3 (beq_iff_eq.mp m1)
  · have m2 := ne_false (has_eval m2 hl.2.1)
    rw [e20] at m2
    exact go 2057 (.inr (.inr rfl)) (tag_of_srcW hsw (τ := 2) m2 (by decide)) m0 y1 y2 y3 (beq_iff_eq.mp m1)

end

#guard_axioms term_read

end

end ProverAsm.Bus.X64.Balance.CutState
