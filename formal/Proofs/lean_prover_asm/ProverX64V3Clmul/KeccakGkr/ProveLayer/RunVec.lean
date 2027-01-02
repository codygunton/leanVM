module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Alloc

/-!
# Walks with vector registers, and elements in lanes (x86-64)

- `AtL.goV`: `AtL.go` with known vector registers; `Went.lanes` gives those of a leaf;
- `AtL.goR`: a walk that writes the frame only, to places of the body;
- `Ke`: what a stretch keeps: some registers, the frame and the caller's bytes but those that it writes; `Ke.trans`, `Went.ke`;
- `Sym.hl`: a value that was moved by halves is the value; `To.nrm` asks a leaf for registers up to it;
- `ev`: the values of a leaf's terms and conditions, from the registers' values as numbers;
- `Reg1.sub`: a part of a region; `EAt.loads`: an element as three loads; `ofE_add`: a sum's limbs.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open LeanVM.Parameters LeanVM.Protocol.Compile

@[expose] public section

/-- `S` with the vector registers `vr`. -/
def withV (vr : List (RegMm × List Sym)) (S : SState) : SState := { S with vregs := vr }

/-- `s`, or `x` where `s` is `x`'s low half with `x`'s high half. -/
def hlB (o : BinOp) (w : Width) (a b : Sym) : Sym := match o, w, b with
  | .or, .W64, .bin .shl .W64 (.bin .shr .W64 x (.lit 32)) (.lit 32) => if a = .un .trunc .W32 x then x else .bin o w a b
  | _, _, _ => .bin o w a b

/-- **The term without the moves by halves** (`vpshufd`, `vpblendd` and `vpermq` of whole lanes). -/
def _root_.NativeRustcX64.Sym.hl : Sym → Sym
  | .bin o w a b => hlB o w a.hl b.hl
  | .un o w a => .un o w a.hl
  | s => s

/-- A check of a leaf's registers up to `Sym.hl`. -/
def nrm (rg : List (Reg64 × Sym)) (vr : List (RegMm × List Sym)) (S : SState) : Bool :=
  rg.all (fun p ↦ decide ((S.reg p.1).map Sym.hl = some p.2)) && vr.all fun p ↦ decide ((S.vreg p.1).map (·.map Sym.hl) = some p.2)

/-- The registers `rs` have the values that they had at the walk's start. -/
def same (rs : List Reg64) : List (Reg64 × Sym) := rs.map fun r ↦ (r, .reg r)

/-- **The lanes of a vector register**, zero past the list. -/
def Lanes (x : BitVec 512) (l : List (BitVec 64)) : Prop := ∀ j, 64 * j < 512 → lane64 x j = l.getD j 0

/-- **What a stretch from `st` to `st'` keeps**: the registers `rs`, the frame but its ranges `dr`, the caller's bytes but those that it takes (`G`) and writes (`D`). -/
structure Ke [Kraken.Labels] (c : LCall) (rs : List Reg64) (dr : List (Nat × Nat)) (G D : BitVec 64 → Prop) (σc σ' : RtState) (st st' : MachineState) : Prop where
  regs : ∀ r ∈ rs, reg st'.data r = reg st.data r
  lst : LSt c.dc 16 (KeepBut c σc st.data.dmem G D) dr st.data σ' st'.data

/-- The directive of a place, `0` at any other stop. -/
def _root_.NativeRustcX64.Sym.Stop.ix : Stop → Nat
  | .at j => j
  | .stuck j => j
  | _ => 0

/-- The leaf stays in the body and writes the frame only. -/
def To.plain (T : To) : Bool := T.hp.isEmpty && decide (T.rsp = 16) && match T.stop with | .at _ => true | .stuck _ => true | _ => false

/-- The limbs of an element. -/
abbrev lE (x : E) : ProverAsm.FieldE.F192 := ProverAsm.Mle.F192.ofE x

end

public section

/-! ## Values -/

section
variable [Kraken.Labels] {env : Env}

theorem ev_bin (o : BinOp) (w : Width) (a b : Sym) : (Sym.bin o w a b).eval env = o.apply w (a.eval env) (b.eval env) := rfl
theorem ev_un (o : UnOp) (w : Width) (a : Sym) : (Sym.un o w a).eval env = o.apply w (a.eval env) := rfl
theorem ev_lit (n : Nat) : (Sym.lit n).eval env = BitVec.ofNat 64 n := rfl
theorem ev_reg (r : Reg64) : (Sym.reg r).eval env = env.regs r := rfl
theorem ev_var (i : Nat) : (Sym.var i).eval env = env.vars i := rfl
theorem ev_loadE (r o n : Nat) : (Sym.load r o n).eval env = env.load r o n := rfl
theorem ev_ite (b : SBool) (x y : Sym) : (Sym.ite b x y).eval env = if b.eval env then x.eval env else y.eval env := rfl
theorem ev_cmp (o : CmpOp) (w : Width) (a b : Sym) : (SBool.cmp o w a b).eval env = o.apply w (a.eval env) (b.eval env) := rfl
theorem ev_not (b : SBool) : (SBool.not b).eval env = !(b.eval env) := rfl
theorem ev_or (a b : SBool) : (SBool.or a b).eval env = (a.eval env || b.eval env) := rfl
theorem ev_and (a b : SBool) : (SBool.and a b).eval env = (a.eval env && b.eval env) := rfl
omit [Kraken.Labels] in
theorem env_reg {m : MachineData} {c : DispCtx} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (r : Reg64) : (VEnv m c rs ro vs ret).regs r = reg m r := rfl
omit [Kraken.Labels] in
theorem env_var {m : MachineData} {c : DispCtx} {rs : List (BitVec 64 × Nat)} {ro : List Nat} {vs : Nat → BitVec 64} {ret : BitVec 64} (i : Nat) : (VEnv m c rs ro vs ret).vars i = vs i := rfl

omit [Kraken.Labels] in
theorem sub_apply {a b : Nat} (h : b ≤ a) : BinOp.apply .sub .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show BitVec.ofNat 64 a = BitVec.ofNat 64 (a - b) + BitVec.ofNat 64 b by rw [← BitVec.ofNat_add]; congr 1; omega, BitVec.add_sub_cancel]

omit [Kraken.Labels] in
theorem addp_apply (p : BitVec 64) (a b : Nat) : BinOp.apply .add .W64 (p + BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = p + BitVec.ofNat 64 (a + b) := by
  rw [ProverX64V3Clmul.Trace.add_apply, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
/-- Rounding down to a multiple of `8`. -/
theorem and8_ap {n : Nat} (hn : n < 2 ^ 64) : BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 18446744073709551608) = BitVec.ofNat 64 (n / 8 * 8) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show n / 8 * 8 < 2 ^ 64 by omega), show n / 8 * 8 = (n >>> 3) <<< 3 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], show 18446744073709551608 % 2 ^ 64 = (2 ^ 61 - 1) <<< 3 by decide]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show 3 + (i - 3) = i by omega]
    · simp [h3, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (show 64 ≤ i by omega))), show 3 + (i - 3) = i by omega]
  · simp [h3]

omit [Kraken.Labels] in
theorem and_self_ap (a : BitVec 64) : BinOp.apply .and .W64 a a = a := by simp [BinOp.apply]

omit [Kraken.Labels] in
theorem xor_ap (a b : BitVec 64) : BinOp.apply .xor .W64 a b = a ^^^ b := by simp only [BinOp.apply, low_W64, ext_W64]

/-- A load of a word that is known. -/
theorem load_ap {r o : Nat} {b x : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) (h : WordAt env.mem0 (b + BitVec.ofNat 64 o) 8 x.toNat) : env.load r o 8 = x := by
  rw [ProverX64V3Clmul.Trace.eval_load (v := x.toNat) (by rw [Env.base_eq hb]; exact h), BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem hlB_eval (o : BinOp) (w : Width) (a b : Sym) : (hlB o w a b).eval env = o.apply w (a.eval env) (b.eval env) := by
  unfold hlB
  split
  · next x =>
    split
    · next h =>
      subst h
      simp only [ev_bin, ev_un, ev_lit]
      generalize x.eval env = v
      have h1 : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := rfl
      simp only [BinOp.apply, UnOp.apply, h1, ext, low]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h : i < 32
      · simp [h, hi]
      · simp [h, hi, show 32 + (i - 32) = i by omega]
    · rfl
  · rfl

theorem hl_eval : ∀ s : Sym, s.hl.eval env = s.eval env
  | .bin o w a b => by rw [Sym.hl, hlB_eval, hl_eval a, hl_eval b]; rfl
  | .un o w a => by rw [Sym.hl, ev_un, hl_eval a]; rfl
  | .lit _ | .reg _ | .var _ | .ptr _ _ | .label _ | .load _ _ _ | .loadx _ _ _ _ | .retAddr | .vreg _ _ | .tern _ _ _ _ _ | .ite _ _ _ => rfl

theorem lanes_of_ok {ls : List Sym} {x : BitVec 512} (h : VecOk env ls x) : Lanes x (ls.map (·.eval env)) := fun j hj ↦ (h j hj).trans (by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ls[j]? <;> rfl)

theorem ok_of_lanes {ls : List Sym} {x : BitVec 512} (h : Lanes x (ls.map (·.eval env))) : VecOk env ls x := fun j hj ↦ (h j hj).trans (by
  unfold vlaneAt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ls[j]? <;> rfl)

end

/-- **The values of a leaf's terms and conditions**, from the values of the registers and the variables as numbers. -/
macro "ev" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp (disch := omega) only [ev_bin, ev_un, ev_lit, ev_reg, ev_var, ev_ite, ev_cmp, ev_not, ev_or, ev_and, env_reg, env_var, vals, List.getD_cons_zero, List.getD_cons_succ, sub_apply, addp_apply, and8_ap, and_self_ap, ProverX64V3Clmul.Trace.add_ofNat_apply,
      ProverX64V3Clmul.Trace.mul_apply, ProverX64V3Clmul.Trace.ult_apply, ProverX64V3Clmul.Trace.eq_apply, $ts,*] $(loc)?)

/-! ## Elements -/

theorem ofE_add (a b : E) : lE (a + b) = (lE a).add (lE b) := by rw [E.add_def]; rfl

theorem ofE_zero : lE 0 = ⟨0, 0, 0⟩ := rfl

theorem ofE_inj {a b : E} (h : lE a = lE b) : a = b := by
  have := congrArg ProverAsm.FieldE.F192.toE h
  exact this

section
variable [Kraken.Labels] {c : DispCtx} {m : MachineData}

omit [Kraken.Labels] in
/-- **A part of a region.** -/
theorem Reg1.sub {b : BitVec 64} {n o k : Nat} (h : Reg1 c m (b, n)) (hk : 0 < k) (ho : o + k ≤ n) : Reg1 c m (b + BitVec.ofNat 64 o, k) := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have hn : b.toNat + n ≤ 2 ^ 64 := h2
  have ho' : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := Sym.toNat_add_ofNat _ _ (by omega)
  refine ⟨hk, fun i hi ↦ by rw [Prove.add_add_ofNat]; exact h1 _ (by omega), by unfold NoWrap; rw [ho']; omega, fun q hq ↦ h3 q ?_⟩
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange hq
  rw [Prove.add_add_ofNat]
  exact inRange_of_lt _ (by omega)

end

theorem inRange_sub {p q : BitVec 64} {o k n : Nat} (h : InRange (p + BitVec.ofNat 64 o) k q) (ho : o + k ≤ n) : InRange p n q := by
  obtain ⟨i, hi, rfl⟩ := eq_add_of_inRange h
  rw [Prove.add_add_ofNat]
  exact inRange_of_lt _ (by omega)

/-- Two parts of an array are apart. -/
theorem not_part {p : BitVec 64} {o k j : Nat} (h : j < o ∨ o + k ≤ j) (ho : o + k ≤ 2 ^ 64) (hj : j < 2 ^ 64) : ¬InRange (p + BitVec.ofNat 64 o) k (p + BitVec.ofNat 64 j) := by
  unfold InRange
  rw [show p + BitVec.ofNat 64 j - (p + BitVec.ofNat 64 o) = BitVec.ofNat 64 j - BitVec.ofNat 64 o by bv_omega, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- Elements whose bytes stay. -/
theorem EsF.agree {d d' : DataMem} {p : BitVec 64} {n : Nat} {f : Nat → E} (h : EsF d p n f) (ha : ∀ j < 24 * n, d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j)) : EsF d' p n f :=
  h.same (bl := [(p, 24 * n)]) (fun b hb q hq ↦ by
    obtain rfl := List.mem_singleton.mp hb
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact ha j hj) (List.mem_singleton_self _) (Nat.le_refl _)

/-- An element at `a + o`, by its three words. -/
theorem _root_.ProverX64V3Clmul.Mle.EqEval.EAt.at3 {d : DataMem} {a : BitVec 64} {x : E} (h : EAt d a x) : WordAt d (a + BitVec.ofNat 64 0) 8 (lE x).c0.toNat ∧ WordAt d (a + BitVec.ofNat 64 8) 8 (lE x).c1.toNat ∧
    WordAt d (a + BitVec.ofNat 64 16) 8 (lE x).c2.toNat := ⟨by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]; exact h.1, h.2.1, h.2.2⟩

theorem eAt_of3 {d : DataMem} {a : BitVec 64} {x : E} (h0 : WordAt d (a + BitVec.ofNat 64 0) 8 (lE x).c0.toNat) (h1 : WordAt d (a + BitVec.ofNat 64 8) 8 (lE x).c1.toNat) (h2 : WordAt d (a + BitVec.ofNat 64 16) 8 (lE x).c2.toNat) :
    EAt d a x := ⟨by rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _] at h0; exact h0, h1, h2⟩

theorem heap1 [Kraken.Labels] {T : To} {env : Env} {r : Nat} {l : List (Nat × Nat)} (h : T.hp = [(r, l)]) {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n)) {q : BitVec 64} (hq : T.Heap env q) : InRange b n q := by
  obtain ⟨x, hx, b', n', hb', hin⟩ := hq
  rw [h] at hx
  obtain rfl := List.mem_singleton.mp hx
  rw [hb] at hb'
  cases hb'
  exact hin

/-- The newest block is apart from the others. -/
theorem LRun.head_off [Kraken.Labels] {c : LCall} {lines : Nat → BitVec 64 × Nat} {b b' : Region} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {d : MachineData} (he : LEntry c)
    (h : LRun c lines (b :: bl) sp' pf' pv σc d) (hb : b' ∈ bl) {q : BitVec 64} (hq : InRange b'.1 b'.2 q) : ¬InRange b.1 b.2 q :=
  ProverX64V3Clmul.Runtime.not_inRange_of_apart ((List.pairwise_cons.mp h.blApart).1 _ hb) (h.block_reg he (List.mem_cons_self ..)).2.2.1 (h.block_reg he (List.mem_cons_of_mem _ hb)).2.2.1 hq

section
variable [Host] {k : Nat} {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {i : Nat} {st : MachineState}

/-- **A walk from a place**, its registers, its words and its vector registers known. -/
theorem AtL.goV {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st)
    (rs : List (BitVec 64 × Nat)) (ro : List Nat) (vs : Nat → BitVec 64) (ret : BitVec 64) {ss : List Nat} {known : List (Reg64 × Sym)} {ws : List Write} {lb : List (Label × Nat)} {al : List (Sym × Nat × Int)}
    {vr : List (RegMm × List Sym)} {dead : List (SBool × Bool)} {Ts : List To}
    (hw : ∃ lv, run code jt cuts i (withV vr (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al)) = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true) (hs : RegionsOk ss rs)
    (hrs : AllOf (Reg1 c.dc st.data) rs) (hap : ∀ i j a b, rs[i]? = some a → rs[j]? = some b → i ≠ j → i + 1 ∉ ro → Apart a.1 a.2 b.1 b.2)
    (hk : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (VEnv st.data c.dc rs ro vs ret)) known)
    (hws : AllOf (fun w ↦ WordAt st.data.dmem ((VEnv st.data c.dc rs ro vs ret).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv st.data c.dc rs ro vs ret)).toNat) ws)
    (hlb : AllOf (fun p ↦ (VEnv st.data c.dc rs ro vs ret).base p.2 = (Kraken.Labels.label! p.1).toBitVec) lb)
    (hal : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs ret) = (VEnv st.data c.dc rs ro vs ret).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ Lanes (st.data.zmms.get512 p.1) (p.2.map (·.eval (VEnv st.data c.dc rs ro vs ret)))) vr)
    (hd : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs ret) ≠ p.2) dead)
    (hret : AllOf (fun T ↦ T.stop.RetOk (VEnv st.data c.dc rs ro vs ret) k) Ts) (hB : AllOf (fun T ↦ ∀ q, T.Heap (VEnv st.data c.dc rs ro vs ret) q → Ours c bl q) Ts)
    {R : MachineState → Prop} (cont : AllOf (fun T ↦ ∀ st', Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc rs ro vs ret) T st st' → Base c lines bl sp' pf' pv σc T.rsp st'.data → Eventually (step1 Host.exe) R st') Ts) :
    Eventually (step1 Host.exe) R st := by
  have L := H.run.lst he H.rsp H.df
  have h0 : Match (VEnv st.data c.dc rs ro vs ret) (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al) st.data :=
    vS_match hs (fun p hp ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact H.rsp
      · exact mem_of_allOf hk hp) (fun w hw ↦ mem_of_allOf hws hw) (fun p hp ↦ mem_of_allOf hlb hp) fun p hp ↦ mem_of_allOf hal hp
  have h1 : Match (VEnv st.data c.dc rs ro vs ret) (withV vr (vS ss ro ((.rsp, .ptr 0 16) :: known) ws lb al)) st.data :=
    { h0 with vregs := fun r ls h ↦ ok_of_lanes (mem_of_allOf hv (vlookup_mem h)) }
  exact H.run.goD hp he H.rsp H.df H.pc (env := VEnv st.data c.dc rs ro vs ret) rfl rfl rfl (L.wfV (fun e he ↦ mem_of_allOf hrs he) hap) h1 (fun p hp ↦ mem_of_allOf hd hp) hw (fun T hT ↦ mem_of_allOf hret hT)
    (fun T hT ↦ mem_of_allOf hB hT) fun T hT st' W ↦ mem_of_allOf cont hT st' W (W.base he H.toBase (mem_of_allOf hB hT))

/-- A register up to `Sym.hl`. -/
theorem Went.nreg {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {rg : List (Reg64 × Sym)} {vr : List (RegMm × List Sym)} (hT : T.more = nrm rg vr) {r : Reg64} {v : Sym}
    (h : (r, v) ∈ rg) : NativeRustcX64.reg st'.data r = v.eval env := by
  obtain ⟨S, hm, h1⟩ := W.raw
  rw [hT] at h1
  have h2 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h1).1 _ h)
  obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h2
  have h3 := hm.regs r u hu
  simp only at e
  rw [← e, hl_eval]
  exact h3

/-- The lanes of a vector register up to `Sym.hl`. -/
theorem Went.lanes {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {rg : List (Reg64 × Sym)} {vr : List (RegMm × List Sym)} (hT : T.more = nrm rg vr) {r : RegMm} {ls : List Sym}
    (h : (r, ls) ∈ vr) : Lanes (st'.data.zmms.get512 r) (ls.map (·.eval env)) := by
  obtain ⟨S, hm, h1⟩ := W.raw
  rw [hT] at h1
  have h2 := of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h1).2 _ h)
  obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp h2
  have h3 := lanes_of_ok (hm.vregs r u hu)
  simp only at e
  rw [← e, List.map_map, show (fun s : Sym ↦ s.eval env) ∘ Sym.hl = fun s ↦ s.eval env from funext fun s ↦ hl_eval s]
  exact h3

/-- **What a walk keeps.** -/
theorem Went.ke {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') (hr : T.rsp = 16) {rs : List Reg64} (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs)
    (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs ((0, 16) :: T.fr) (fun _ ↦ False) (T.Heap env) σc σc st st' :=
  ⟨fun r hr' ↦ (W.regs _ (h r hr')).trans (e r), hr ▸ W.lst⟩

omit [Host] in
/-- **Two stretches in turn.** -/
theorem Ke.trans [Kraken.Labels] {rs : List Reg64} {dr dr' : List (Nat × Nat)} {G D G' D' : BitVec 64 → Prop} {σ0 σ1 σ2 : RtState} {s0 s1 s2 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1)
    (h' : Ke c rs dr' G' D' σ1 σ2 s1 s2) : Ke c rs (dr ++ dr') (fun q ↦ G q ∨ G' q) (fun q ↦ D q ∨ D' q) σ0 σ2 s0 s2 := by
  refine ⟨fun r hr ↦ (h'.regs r hr).trans (h.regs r hr), ?_⟩
  refine LSt.trans (h.lst.sub fun q hq ↦ ⟨hq.1, fun hg ↦ hq.2.1 (.inl hg), fun hg ↦ hq.2.2 (.inl hg)⟩) (h'.lst.sub fun q hq ↦ ?_)
  have h1 := h.lst.keep q ⟨hq.1, fun hg ↦ hq.2.1 (.inl hg), fun hg ↦ hq.2.2 (.inl hg)⟩
  exact ⟨⟨h1.2.1, h1.2.2, hq.1.2.2⟩, fun hg ↦ hq.2.1 (.inr hg), fun hg ↦ hq.2.2 (.inr hg)⟩

omit [Host] in
theorem Ke.mono [Kraken.Labels] {rs rs' : List Reg64} {dr dr' : List (Nat × Nat)} {G D G' D' : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1) (hr : ∀ r ∈ rs', r ∈ rs)
    (hd : ∀ x ∈ dr, x ∈ dr') (hG : ∀ q, G q → G' q) (hD : ∀ q, D q → D' q) : Ke c rs' dr' G' D' σ0 σ1 s0 s1 :=
  ⟨fun r h' ↦ h.regs r (hr r h'), let L := h.lst.sub (X' := KeepBut c σ0 s0.data.dmem G' D') fun q hq ↦ ⟨hq.1, fun h ↦ hq.2.1 (hG q h), fun h ↦ hq.2.2 (hD q h)⟩
    ⟨L.fr, L.off, L.rsp, L.df, L.rbp, L.stk, L.rt, L.keep, hd _ L.low, fun j hj ho ↦ L.frame j hj fun ab hab ↦ ho ab (hd ab hab), L.hole⟩⟩

theorem Ke.refl (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st) (rs : List Reg64) : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st :=
  ⟨fun _ _ ↦ rfl, (H.run.lst he H.rsp H.df).sub fun _ hq ↦ hq.1⟩

omit [Host] in
/-- Words of the frame off what a stretch writes. -/
theorem Ke.fw [Kraken.Labels] {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ0 σ1 : RtState} {s0 s1 : MachineState} (h : Ke c rs dr G D σ0 σ1 s0 s1) {ws : List (Nat × BitVec 64)} (hF : FWs c s0.data.dmem ws)
    (ho : ((ws.map (·.1)).all fun o ↦ decide (o + 8 ≤ 74480) && dr.all fun ab ↦ decide (o + 8 ≤ ab.1) || decide (ab.2 ≤ o)) = true := by rfl) : FWs c s1.data.dmem ws := hF.keep h.lst (offW_of ho)

/-- Blocks that a stretch does not take or write. -/
theorem Ke.blk {rs : List Reg64} {dr : List (Nat × Nat)} {G D : BitVec 64 → Prop} {σ1 : RtState} {s0 s1 : MachineState} (h : Ke c rs dr G D σc σ1 s0 s1) (he : LEntry c) (R : LRun c lines bl sp' pf' pv σc s0.data) {bl' : List Region}
    (hs : ∀ b ∈ bl', b ∈ bl) (ho : ∀ b ∈ bl', ∀ q, InRange b.1 b.2 q → ¬G q ∧ ¬D q) : BlSame bl' s0.data.dmem s1.data.dmem := fun b hb q hq ↦ R.block_keep he (hs b hb) h.lst hq (ho b hb q hq).1 (ho b hb q hq).2

/-- **What a walk keeps that writes nothing**, but below its RSP. -/
theorem Went.kf {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {rs : List Reg64} (h : ∀ r ∈ rs, (r, Sym.reg r) ∈ T.regs) (hp : T.hp = [] := by rfl) (hf : T.fr = [] := by rfl)
    (hr : T.rsp = 16 := by rfl) (e : ∀ r, env.regs r = NativeRustcX64.reg st.data r := by intro r; rfl) : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σc σc st st' :=
  (W.ke hr h e).mono (fun _ h ↦ h) (by rw [hf]; exact fun _ h ↦ h) (fun _ h ↦ h) fun _ h ↦ heap0 hp h

/-- A register that the walk leaves. -/
theorem Went.sam {env : Env} {T : To} {st' : MachineState} (W : Went k c lines bl sp' pf' pv σc env T st st') {r : Reg64} {x : BitVec 64} (hx : NativeRustcX64.reg st.data r = x) (h : (r, Sym.reg r) ∈ T.regs)
    (e : env.regs r = NativeRustcX64.reg st.data r := by rfl) : NativeRustcX64.reg st'.data r = x := ((W.regs _ h).trans e).trans hx

omit [Host] in
theorem Ke.tf [Kraken.Labels] {rs : List Reg64} {σ0 σ1 σ2 : RtState} {s0 s1 s2 : MachineState} (h : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ0 σ1 s0 s1)
    (h' : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ1 σ2 s1 s2) : Ke c rs [(0, 16)] (fun _ ↦ False) (fun _ ↦ False) σ0 σ2 s0 s2 :=
  (h.trans h').mono (fun _ h ↦ h) (fun _ h ↦ (List.mem_append.mp h).elim id id) (fun _ h ↦ h.elim id id) fun _ h ↦ h.elim id id

/-- **A walk that writes the frame only**, to places of the body. The regions past the frame are only read. -/
theorem AtL.goR {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k) (he : LEntry c) (H : AtL k c lines bl sp' pf' pv σc i st)
    (rs : List (BitVec 64 × Nat)) (vs : Nat → BitVec 64) {ro ss : List Nat} {known : List (Reg64 × Sym)} {ws : List Write} {al : List (Sym × Nat × Int)}
    {vr : List (RegMm × List Sym)} {dead : List (SBool × Bool)} {Ts : List To}
    (hw : ∃ lv, run code jt cuts i (withV vr (vS ss ro ((.rsp, .ptr 0 16) :: known) ws [] al)) = some lv ∧ lv.all (fun lf ↦ deadLf dead lf || Ts.any (·.ok lf)) = true) (hs : RegionsOk ss rs)
    (hro : ((List.range rs.length).all fun j ↦ decide (j + 1 ∈ ro)) = true) (hT : Ts.all To.plain = true)
    (hrs : AllOf (Reg1 c.dc st.data) rs)
    (hk : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (VEnv st.data c.dc rs ro vs)) known)
    (hws : AllOf (fun w ↦ WordAt st.data.dmem ((VEnv st.data c.dc rs ro vs).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (VEnv st.data c.dc rs ro vs)).toNat) ws)
    (hal : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs) = (VEnv st.data c.dc rs ro vs).base p.2.1 + BitVec.ofInt 64 p.2.2) al)
    (hv : AllOf (fun p ↦ Lanes (st.data.zmms.get512 p.1) (p.2.map (·.eval (VEnv st.data c.dc rs ro vs)))) vr)
    (hd : AllOf (fun p ↦ p.1.eval (VEnv st.data c.dc rs ro vs) ≠ p.2) dead)
    {R : MachineState → Prop} (cont : AllOf (fun T ↦ ∀ st', AtL k c lines bl sp' pf' pv σc T.stop.ix st' → Went k c lines bl sp' pf' pv σc (VEnv st.data c.dc rs ro vs) T st st' → Eventually (step1 Host.exe) R st') Ts) :
    Eventually (step1 Host.exe) R st := by
  have hpl : ∀ T ∈ Ts, T.hp = [] ∧ T.rsp = 16 ∧ (T.stop = .at T.stop.ix ∨ T.stop = .stuck T.stop.ix) := fun T h ↦ by
    have := List.all_eq_true.mp hT T h
    simp only [To.plain, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at this
    refine ⟨this.1.1, this.1.2, ?_⟩
    have h3 := this.2
    split at h3
    · next h => rw [h]; exact .inl rfl
    · next h => rw [h]; exact .inr rfl
    · cases h3
  refine H.goV hp he rs ro vs 0 hw hs hrs (ap_ro fun j hj ↦ of_decide_eq_true (List.all_eq_true.mp hro j (List.mem_range.mpr hj))) hk hws trivial hal hv hd (NativeRustcX64.Sym.Cfg.allOf_of_forall fun T h ↦ ?_)
    (NativeRustcX64.Sym.Cfg.allOf_of_forall fun T h ↦ ours0 (hpl T h).1) (NativeRustcX64.Sym.Cfg.allOf_of_forall fun T h st' W _ ↦ mem_of_allOf cont h st' ?_ W)
  · rcases (hpl T h).2.2 with e | e <;> rw [e] <;> trivial
  · exact W.at he H (ours0 (hpl T h).1) (hpl T h).2.2 (hpl T h).2.1

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.AtL.goR
