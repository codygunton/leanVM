module

public import ProverAsm.Whir.Open.Target.Transpose
public import ProverAsm.Whir.X64.Ring.Loops
public import ProverAsm.Whir.Open.Target.Walks
public import ProverAsm.Whir.Open.Target.Loops
import all ProverAsm.Whir.Open.Target.Walks
import all ProverAsm.Whir.Open.Target.Loops
import ProverAsm.Whir.X64.Ring.Phi
import ProverAsm.Bus.X64.TableInputs.Powers
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.Mono
import ProverAsm.Heavy

/-!
# The coordinate weights times the first power (x86-64)

From directive 1793 to 1891: the sum over the 192 words of the transposition, of which only the end matters here, and the loop that writes each coordinate weight times the first power of the batching challenge at 640.
-/

namespace ProverAsm.Whir.Open.Target

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Whir.X64.FoldRows (add64 xor64 clmul64 clmulhi64 shr64 cl ch xo zS nibS shr60)
open ProverAsm.Whir.X64.Ring (redS redS_eval shuf_nib tabVecOk)
open ProverAsm.Field.Lanes
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- A vector register of the lanes `u` and `v`, the others zero. -/
def Lanes [Host] (m : MachineData) (r : RegMm) (u v : BitVec 64) : Prop := ∃ (env : Sym.Env) (x y : Sym), VecOk env [x, y] (m.zmms.get512 r) ∧ x.eval env = u ∧ y.eval env = v

/-! ## The product, as the code computes it -/

/-- The coefficients' words, of the low (`cl`) or high (`ch`) halves of the six carry-less products. -/
def sc0 (f : Sym → Sym → Sym) : Sym := xo (xo (f (.var 41) (.var 25)) (xo (f (.var 45) (xo (.var 26) (.var 25))) (f (.var 40) (.var 24)))) (f (.var 42) (.var 26))
def sc1 (f : Sym → Sym → Sym) : Sym := xo (f (.var 43) (xo (.var 25) (.var 24))) (xo (f (.var 45) (xo (.var 26) (.var 25))) (f (.var 40) (.var 24)))
def sc2 (f : Sym → Sym → Sym) : Sym := xo (f (.var 44) (xo (.var 26) (.var 24))) (xo (f (.var 40) (.var 24)) (f (.var 41) (.var 25)))

/-- The product's words. -/
def scW (j : Nat) : Sym :=
  let t := [Sym.var 46, .var 47]
  match j with
  | 0 => redS (sc0 cl) (sc0 ch) (shufLaneSym t [shr60 (sc0 ch), shr60 (sc1 ch)] 0)
  | 1 => redS (sc1 cl) (sc1 ch) (shufLaneSym t [shr60 (sc0 ch), shr60 (sc1 ch)] 1)
  | _ => xo (xo (xo (sc2 cl) (shufLaneSym t [nibS (sc2 ch), nibS (sc2 ch)] 0)) (.bin .mul .W64 (zS (sc2 ch)) (.lit 8))) (zS (sc2 ch))

/-- **Where the product's loop is at `j`.** -/
structure Sc [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (d1 : DataMem) (kb : List (BitVec 64 × Nat))
    (σ' : RtState) (own : List (BitVec 64 × Nat)) (s : Sponge) (ws : List (Nat × Nat)) (v14 vbp : BitVec 64) (p : E) (cw : List E) (j : Nat) (m : MachineData) : Prop where
  bag : Bag rt S σ T pool wp tb cell sc a m0 d1 kb [(13400, 4608)] openFrame σ' own s ws m
  r12 : reg m .r12 = 1#64
  r13 : reg m .r13 = lw2 p
  r14 : reg m .r14 = v14
  rbp : reg m .rbp = vbp
  r15 : reg m .r15 = 1#64
  mm0 : TwoLanes m .mm0
  mm10 : Lanes m .mm10 (lw0 p) (lw1 p)
  mm1 : Lanes m .mm1 (lw2 p) (lw1 p ^^^ lw0 p)
  mm2 : Lanes m .mm2 (lw0 p ^^^ lw2 p) (lw1 p ^^^ lw2 p)
  done : ∀ i < j, EsAt m.dmem (slot m0 openFrame (640 + 24 * i)) [p * cw.getD i 0]

end

public section

section
variable [Kraken.Labels] {env : Env} {p w : E} (h40 : env.vars 40 = lw0 p) (h41 : env.vars 41 = lw1 p) (h42 : env.vars 42 = lw2 p) (h43 : env.vars 43 = lw1 p ^^^ lw0 p) (h44 : env.vars 44 = lw0 p ^^^ lw2 p)
  (h45 : env.vars 45 = lw1 p ^^^ lw2 p) (h24 : env.vars 24 = lw0 w) (h25 : env.vars 25 = lw1 w) (h26 : env.vars 26 = lw2 w) (h46 : env.vars 46 = BitVec.ofNat 64 tab0) (h47 : env.vars 47 = BitVec.ofNat 64 tab1)
include h40 h41 h42 h43 h44 h45 h24 h25 h26 h46 h47

/-- **The product's words are its limbs.** -/
theorem sc_eval : (scW 0).eval env = lw0 (p * w) ∧ (scW 1).eval env = lw1 (p * w) ∧ (scW 2).eval env = lw2 (p * w) := by
  have ht : VecOk env [.var 46, .var 47] tabVec := tabVecOk h46 h47
  have s60 : ∀ x : Sym, (shr60 x).eval env = x.eval env >>> 60 := fun x ↦ shr64 _ (by decide)
  have c0 : red ((sc0 cl).eval env) ((sc0 ch).eval env) = lw0 (p * w) := by
    simp only [sc0, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h40, h41, h42, h45, h24, h25, h26]
    rw [mul_c0]
    congr 1 <;> ac_rfl
  have c1 : red ((sc1 cl).eval env) ((sc1 ch).eval env) = lw1 (p * w) := by
    simp only [sc1, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h40, h43, h45, h24, h25, h26]
    rw [mul_c1]
    congr 1 <;> ac_rfl
  have c2 : red ((sc2 cl).eval env) ((sc2 ch).eval env) = lw2 (p * w) := by
    simp only [sc2, cl, ch, xo, Sym.eval, xor64, clmul64, clmulhi64, h40, h41, h44, h24, h25, h26]
    rw [mul_c2]
    congr 1 <;> ac_rfl
  refine ⟨(redS_eval (shuf_nib (lm := [shr60 (sc0 ch), shr60 (sc1 ch)]) (j := 0) ht (by decide) (s60 (sc0 ch)))).trans c0, (redS_eval (shuf_nib (lm := [shr60 (sc0 ch), shr60 (sc1 ch)]) (j := 1) ht (by decide) (s60 (sc1 ch)))).trans c1, ?_⟩
  have hsh : (shufLaneSym [.var 46, .var 47] [nibS (sc2 ch), nibS (sc2 ch)] 0).eval env = spill ((sc2 ch).eval env >>> 60) := shuf_nib ht (by decide) ProverAsm.Whir.X64.FoldRows.nib_eval
  rw [← c2, red_asm]
  show BinOp.apply .xor .W64 (BinOp.apply .xor .W64 (BinOp.apply .xor .W64 ((sc2 cl).eval env) ((shufLaneSym [.var 46, .var 47] [nibS (sc2 ch), nibS (sc2 ch)] 0).eval env)) (BinOp.apply .mul .W64 ((zS (sc2 ch)).eval env) (BitVec.ofNat 64 8)))
    ((zS (sc2 ch)).eval env) = _
  rw [hsh, xor64, xor64, xor64, ProverAsm.Whir.X64.FoldRows.mul64, ProverX64V3Clmul.Pool.GPowers.mul8_eq]
  simp only [zS, Sym.eval, xor64, add64]
  ac_rfl

end

/-- The lanes of the reduction's table. -/
theorem table_digits : ∀ i : Fin 8, shuffleA.getD i.val 0 = UInt8.ofNat (tab0 / 256 ^ i.val) ∧ shuffleA.getD (8 + i.val) 0 = UInt8.ofNat (tab1 / 256 ^ i.val) := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 : MachineData} {d1 : DataMem} {k : Nat}
  {kb own : List (BitVec 64 × Nat)} {fs : List (Nat × Nat)} {f : Nat} {s : Sponge} {ws : List (Nat × Nat)} {s0 st st' : MachineState} {R : MachineState → Prop} {v13 v14 vbp : BitVec 64} {wo : List Nat}
  {A : Cut2} {vs : List (BitVec 64)} {p : E} {cw : List E}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Env'" => RingEnv rt S Sr σ T pool wp tb cell sc a m0 k
local notation "Tr'" => Tr rt S σ T pool wp tb cell sc a m0 d1 kb fs σ' own s ws v13 v14 vbp
local notation "Sc'" => Sc rt S σ T pool wp tb cell sc a m0 d1 kb σ' own s ws v14 vbp p cw

theorem Lanes.two {m : MachineData} {r : RegMm} {u v : BitVec 64} (h : Lanes m r u v) : TwoLanes m r := let ⟨e, x, y, h, _⟩ := h; ⟨e, x, y, h⟩

/-- **The reduction's table** at a cut: read-only data, aligned, with its two words. -/
theorem table_now (E : Env') (b : Bag rt S σ T pool wp tb cell sc a m0 d1 kb fs f σ' own s ws st.data) :
    Seen S m0 0 st.data.dmem (addrOf ".LCPI648_0", 16) ∧ (addrOf ".LCPI648_0").toNat % 16 = 0 ∧
      WordAt st.data.dmem (addrOf ".LCPI648_0" + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 tab0).toNat ∧ WordAt st.data.dmem (addrOf ".LCPI648_0" + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 tab1).toNat := by
  have hro : (addrOf ".LCPI648_0", 16) ∈ openReadOnly := List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(".LCPI648_0", shuffleA), List.mem_append_left _ List.mem_cons_self, rfl⟩))
  have ht := ((Ring.tables_at E.pre).2.1 (".LCPI648_0", shuffleA) (List.mem_append_left _ List.mem_cons_self)).1
  have Rr := ro_of E.pre E.img
  have hb : ∀ i < 16, st.data.dmem.get? (addrOf ".LCPI648_0" + BitVec.ofNat 64 i) = some (shuffleA.getD i 0) := fun i hi ↦ by
    have hl : i < shuffleA.length := hi
    refine (Rr.now E.home b.hold.kept ⟨_, hro, inRange_lt' hi⟩).1.trans ((ht.1 i hl).trans ?_)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]
    rfl
  refine ⟨(table_seen E b hro (show 0 < 16 by decide)).1, ht.2, ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_, ProverAsm.Runtime.wordAt_of_digits (by decide) fun i hi ↦ ?_⟩
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hb i (by omega)]
    exact congrArg some (table_digits ⟨i, hi⟩).1
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb (8 + i) (by omega)]
    exact congrArg some (table_digits ⟨i, hi⟩).2

omit [Host] in
/-- The table's alignment, as a template asks it. -/
theorem align_ok {x : BitVec 64} (h : x.toNat % 16 = 0) : (BinOp.apply .and .W64 (x + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1 := by
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, ProverAsm.Whir.X64.FoldRows.and15_toNat, h]
  decide

omit [Host] in
theorem fb_ptr (x d : Nat) : fb m0 + BitVec.ofNat 64 x + BitVec.ofInt 64 (d : Int) = fb m0 + BitVec.ofNat 64 (x + d) := by
  rw [BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **A walk from any template**, its conditions in lists. -/
theorem list_walk (E : Env') {g : Nat → BitVec 64} {lv : List Leaf} (hw : run code jt cuts A.i A.S = some lv) (hP : Places st.data.dmem (A.regions g)) (hpc : st.pc = Host.addrOf (k + A.i))
    (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (A.envAt k g st.data)) A.regs)
    (hwd : AllOf (fun w ↦ w.n = 8 ∧ WordAt st.data.dmem ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 w.off) 8 (w.v.eval (A.envAt k g st.data)).toNat) A.words)
    (hlab : AllOf (fun p ↦ (A.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) A.labels)
    (hal : AllOf (fun p ↦ p.1.eval (A.envAt k g st.data) = (A.envAt k g st.data).base p.2.1 + BitVec.ofInt 64 p.2.2) A.aliases) (hv : AllOf (fun p ↦ VecOk (A.envAt k g st.data) p.2 (st.data.zmms.get512 p.1)) A.vregs)
    (hb : AllOf (fun p ↦ (p.1.eval (A.envAt k g st.data)).toNat < p.2) A.bounds) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k g st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st :=
  any_walk (s0 := st) E.placed hw hP hpc (fun _ h ↦ mem_of_allOf hregs h) (fun _ h ↦ mem_of_allOf hwd h) (fun _ h ↦ mem_of_allOf hlab h) (fun _ h ↦ mem_of_allOf hal h) (fun _ h ↦ mem_of_allOf hv h) (fun _ h ↦ mem_of_allOf hb h) hret
    (ProverAsm.Runtime.Reaches.refl st) (allOf_imp (fun _ h st' hl _ ↦ h st' hl) cont)

/-- RSP at a cut, as a template on a piece of the frame has it. -/
theorem rsp_fb {kb' own' : List (BitVec 64 × Nat)} {fs' ws' : List (Nat × Nat)} (b : Bag rt S σ T pool wp tb cell sc a m0 d1 kb' fs' openFrame σ' own' s ws' st.data) : reg st.data .rsp = fb m0 + BitVec.ofInt 64 8 := by
  show rspOf st.data = _
  rw [b.hold.kept.rsp]
  exact body_rsp openFrame

/-! ## The sum over the transposition's words -/

/-- At the sum's loop, word `i`. -/
theorem sum_step (E : Env') (hk : ClearT ws fs) {i : Nat} (hi : i < 192) (hpc : st.pc = Host.addrOf (k + 1798)) (ht : Tr' st.data) (h0 : TwoLanes st.data .mm0) (hcx : reg st.data .rcx = fb m0 + BitVec.ofNat 64 (13424 + 24 * i)) (hdx : reg st.data .rdx = BitVec.ofNat 64 i) :
    Eventually (step1 Host.exe) (fun st' ↦ (i + 1 < 192 ∧ st'.pc = Host.addrOf (k + 1798) ∧ Tr' st'.data ∧ TwoLanes st'.data .mm0 ∧ reg st'.data .rcx = fb m0 + BitVec.ofNat 64 (13424 + 24 * (i + 1)) ∧
      reg st'.data .rdx = BitVec.ofNat 64 (i + 1)) ∨ (st'.pc = Host.addrOf (k + 1833) ∧ Tr' st'.data ∧ TwoLanes st'.data .mm0)) st := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  obtain ⟨env', z0, z1, hv'⟩ := h0
  let vs := trG (fb m0 + BitVec.ofNat 64 (13408 + 24 * i)) (fb m0 + BitVec.ofNat 64 (11872 + 8 * i)) (BitVec.ofNat 64 i) 0 (reg st.data .rax) 0 0 0 v13 v14 vbp (y0.eval env) (y1.eval env) (z0.eval env') (z1.eval env')
  have hP : Places st.data.dmem (l8.regions (gh m0 vs)) := by
    refine fr_places E ht (L := [(0, 16), (13408 + 24 * i, 24), (11872 + 8 * i, 8)])
      (congrArg (fun x ↦ [(x, 16), (fb m0 + BitVec.ofNat 64 (13408 + 24 * i), 24), (fb m0 + BitVec.ofNat 64 (11872 + 8 * i), 8)]) (fb_zero m0)) (fun x hx ↦ ?_) ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp only <;> omega
    · refine List.pairwise_cons.mpr ⟨fun x hx ↦ .inl ?_, List.pairwise_pair.mpr (.inr (by simp only; omega))⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> simp only <;> omega
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (i + 1) := (add64 _ _).trans (BitVec.ofNat_add _ _).symm
  have leaf : ∀ st' cs stp, (⟨cs, v8.S0, stp⟩ : Leaf).Holds (l8.envAt k (gh m0 vs) st.data) k st' → Tr' st'.data ∧ TwoLanes st'.data .mm0 ∧ reg st'.data .rcx = fb m0 + BitVec.ofNat 64 (13424 + 24 * (i + 1)) ∧
      reg st'.data .rdx = BitVec.ofNat 64 (i + 1) := fun st' cs stp hl ↦ ⟨ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v8.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk,
        ⟨_, _, _, hl.1.vregs .mm0 [vlaneAt ((v8.S0.vreg .mm0).getD []) 0, vlaneAt ((v8.S0.vreg .mm0).getD []) 1] (show v8.S0.vreg .mm0 = some _ by decide +kernel)⟩,
        ((hl.1.regs .rcx (.ptr 1 40) (show v8.S0.reg .rcx = some (.ptr 1 40) by decide +kernel)).trans (fb_ptr (13408 + 24 * i) 40)).trans (by rw [show 13408 + 24 * i + 40 = 13424 + 24 * (i + 1) by omega]),
        (hl.1.regs .rdx (.bin .add .W64 (.var 20) (.lit 1)) (show v8.S0.reg .rdx = some (.bin .add .W64 (.var 20) (.lit 1)) by decide +kernel)).trans e1⟩
  refine ht.walk E hP rfl v8 hpc rfl ⟨hcx.trans ((fb_ptr (13408 + 24 * i) 16).trans (by rw [show 13408 + 24 * i + 16 = 13424 + 24 * i by omega])).symm, hdx, rfl, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, trivial⟩ trivial rfl ⟨?_, trivial⟩
    ⟨vec_two hv rfl rfl, vec_two hv' rfl rfl, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ ⟨fun st' hl ↦ .done _ (.inl ⟨?_, hl.2.2, leaf st' _ _ hl⟩), fun st' hl ↦ .done _ (.inr ⟨hl.2.2, (leaf st' _ _ hl).1, (leaf st' _ _ hl).2.1⟩), trivial⟩
  · show BinOp.apply .add .W64 (fb m0 + BitVec.ofInt 64 8) (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8)) = fb m0 + BitVec.ofNat 64 (11872 + 8 * i) + BitVec.ofInt 64 (-11864)
    have h := alias_add (fb m0) 0 (8 * i) 11872 (-11864) (by decide)
    rw [Nat.zero_add] at h
    rw [show BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 8) = BitVec.ofNat 64 (8 * i) by rw [Checks.mul_lit, Nat.mul_comm]]
    exact h
  · have ht := not_eq_test (x := BinOp.apply .add .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 1)) (y := BitVec.ofNat 64 192) hl.2.1.1
    rw [e1] at ht
    have hn := of_decide_eq_true ht.symm
    rw [Ne, ofNat_inj (by omega) (by decide)] at hn
    omega

/-- **The whole sum**, from 1793 to 1833. -/
theorem sum_all (E : Env') (hk : ClearT ws fs) (hpc : st.pc = Host.addrOf (k + 1793)) (ht : Tr' st.data) : Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1833) ∧ Tr' st'.data ∧ TwoLanes st'.data .mm0) st := by
  have loop : ∀ n i (st : MachineState), 192 - i = n → i < 192 → st.pc = Host.addrOf (k + 1798) → Tr' st.data → TwoLanes st.data .mm0 → reg st.data .rcx = fb m0 + BitVec.ofNat 64 (13424 + 24 * i) → reg st.data .rdx = BitVec.ofNat 64 i →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1833) ∧ Tr' st'.data ∧ TwoLanes st'.data .mm0) st := by
    intro n
    induction n with
    | zero => exact fun i _ hn hi ↦ by omega
    | succ n ih => exact fun i st hn hi h1 h2 h3 h4 h5 ↦ (sum_step E hk hi h1 h2 h3 h4 h5).bind fun st' h ↦ h.elim (fun ⟨g1, g2, g3, g4, g5, g6⟩ ↦ ih (i + 1) st' (by omega) g1 g2 g3 g4 g5 g6) fun h ↦ .done _ h
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  let vs := trG 0 0 (reg st.data .rax) (reg st.data .rcx) 0 0 0 0 v13 v14 vbp (y0.eval env) (y1.eval env) 0 0
  have hP : Places st.data.dmem (l7.regions (gh m0 vs)) := one_place E ht rfl
  refine ht.walk E hP rfl v7 hpc rfl ⟨rfl, rfl, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, trivial⟩ trivial rfl trivial ⟨vec_two hv rfl rfl, trivial⟩ trivial ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  refine loop 192 0 st' rfl (by decide) hl.2.2 (ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v7.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk)
    ⟨_, _, _, hl.1.vregs .mm0 [.lit 0, .lit 0] (show v7.S0.vreg .mm0 = some [.lit 0, .lit 0] by decide +kernel)⟩ ?_ (hl.1.regs .rdx (.lit 0) (show v7.S0.reg .rdx = some (.lit 0) by decide +kernel))
  have h := hl.1.regs .rcx (.ptr 0 13424) (show v7.S0.reg .rcx = some (.ptr 0 13424) by decide +kernel)
  exact h

/-! ## The products -/

/-- **The products' loop starts**, 1833 to 1842. -/
theorem to_scale (E : Env') (ht : Tr rt S σ T pool wp tb cell sc a m0 d1 kb [(13400, 4608)] σ' own s ws (lw2 p) v14 vbp st.data) (h0 : TwoLanes st.data .mm0) (hpc : st.pc = Host.addrOf (k + 1833))
    (w0 : ws.lookup 192 = some (lw0 p).toNat) (w1 : ws.lookup 200 = some (lw1 p).toNat) (hk : ClearT ws [(13400, 4608)]) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1842) ∧ reg st'.data .rcx = BitVec.ofNat 64 (24 * 0) ∧ Sc' 0 st'.data) st := by
  obtain ⟨env, y0, y1, hv⟩ := ht.mm5
  obtain ⟨env', z0, z1, hv'⟩ := h0
  let vs := trG 0 0 (lw0 p) (lw1 p) (reg st.data .rax) 0 0 0 (lw2 p) v14 vbp (y0.eval env) (y1.eval env) (z0.eval env') (z1.eval env')
  have hP : Places st.data.dmem (l9.regions (gh m0 vs)) := fr_places E ht (L := [(0, 18072)]) (congrArg (fun x ↦ [(x, 18072)]) (fb_zero m0)) (fun x hx ↦ by rw [List.mem_singleton.mp hx]; decide) (List.pairwise_singleton _ _)
  have hw : ∀ {o : Nat} {v : BitVec 64}, ws.lookup o = some v.toNat → WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (o + 8)) 8 v.toNat := fun {o v} h ↦ by rw [fb_slot]; exact ht.bag.get o h
  have hal : (BinOp.apply .and .W64 (fb m0 + BitVec.ofInt 64 ((192 + 8 : Nat) : Int)) (BitVec.ofNat 64 15)).toNat < 1 := by
    have h1 := al_ok E.home E.fits (o := 192) (by decide) (by decide)
    rw [BitVec.ofInt_natCast, fb_slot]
    simpa [BinOp.apply, ext, low] using h1
  refine ht.walk E hP rfl v9 hpc rfl ⟨rfl, ht.r12, ht.r13, ht.r14, ht.rbp, ht.r15, trivial⟩ ⟨⟨rfl, hw w0⟩, ⟨rfl, hw w1⟩, trivial⟩ rfl trivial ⟨vec_two hv rfl rfl, vec_two hv' rfl rfl, trivial⟩ ⟨hal, trivial⟩ ⟨trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ ⟨hl.2.2, hl.1.regs .rcx (.lit 0) (show v9.S0.reg .rcx = some (.lit 0) by decide +kernel), ?_⟩, trivial⟩
  have h := ht.leaf E hP hl rfl ⟨rfl, rfl, rfl⟩ [] (show trOk ⟨[], v9.S0, .ret (.lit 0)⟩ [] = true by decide +kernel) (fun p hp ↦ by cases hp) hk
  exact ⟨h.bag, h.r12, h.r13, h.r14, h.rbp, h.r15, ⟨_, _, _, hl.1.vregs .mm0 [.var 36, .var 37] (show v9.S0.vreg .mm0 = some _ by decide +kernel)⟩,
    ⟨_, _, _, hl.1.vregs .mm10 [.var 20, .var 21] (show v9.S0.vreg .mm10 = some _ by decide +kernel), rfl, rfl⟩,
    ⟨_, _, _, hl.1.vregs .mm1 [.var 30, .bin .xor .W64 (.var 21) (.var 20)] (show v9.S0.vreg .mm1 = some _ by decide +kernel), rfl, xor64 _ _⟩,
    ⟨_, _, _, hl.1.vregs .mm2 [.bin .xor .W64 (.var 20) (.var 30), .bin .xor .W64 (.var 21) (.var 30)] (show v9.S0.vreg .mm2 = some _ by decide +kernel), xor64 _ _, xor64 _ _⟩, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **One product.** -/
theorem scale_step (E : Env') (hcw : EsAt d1 (slot m0 openFrame 13400) cw) (hl192 : cw.length = 192) (hwo : ws.map (·.1) = wo) (hc : clearOffs [(640, 5248)] wo = true) {j : Nat} (hj : j < 192) (hpc : st.pc = Host.addrOf (k + 1842))
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (24 * j)) (h : Sc' j st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ (j + 1 < 192 ∧ st'.pc = Host.addrOf (k + 1842) ∧ reg st'.data .rcx = BitVec.ofNat 64 (24 * (j + 1)) ∧ Sc' (j + 1) st'.data) ∨
      (j + 1 = 192 ∧ st'.pc = Host.addrOf (k + 1891) ∧ Sc' 192 st'.data ∧ TwoLanes st'.data .mm8)) st := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨g1, g2, g3, g4⟩ := table_now E h.bag
  obtain ⟨e0, x0, y0, u0⟩ := h.mm0
  obtain ⟨e10, x10, y10, u10, u10a, u10b⟩ := h.mm10
  obtain ⟨e1, x1, y1, u1, u1a, u1b⟩ := h.mm1
  obtain ⟨e2, x2, y2, u2, u2a, u2b⟩ := h.mm2
  let w := cw.getD j 0
  let vs : List (BitVec 64) := [addrOf ".LCPI648_0", fb m0 + BitVec.ofNat 64 (13408 + 24 * j), BitVec.ofNat 64 (24 * j), 0, reg st.data .rax, fb m0 + BitVec.ofNat 64 (648 + 24 * j), lw0 w, lw1 w, lw2 w, 0, 0, 0, lw2 p, v14, vbp, 0, 0, 0,
    x0.eval e0, y0.eval e0, 0, 0, lw0 p, lw1 p, lw2 p, lw1 p ^^^ lw0 p, lw0 p ^^^ lw2 p, lw1 p ^^^ lw2 p, BitVec.ofNat 64 tab0, BitVec.ofNat 64 tab1]
  have hrs : l10.regions (gh m0 vs) = [(fb m0, 16), (addrOf ".LCPI648_0", 16), (fb m0 + BitVec.ofNat 64 (13408 + 24 * j), 24), (fb m0 + BitVec.ofNat 64 (648 + 24 * j), 24)] := rfl
  have zero := fb_zero m0
  have hP : Places st.data.dmem (l10.regions (gh m0 vs)) := by
    rw [hrs]
    have hk := h.bag.hold.kept
    have r0 : Mapped st.data.dmem (fb m0) 16 ∧ NoWrap (fb m0) 16 := by rw [zero]; exact fr_region E hk (by decide)
    have a1 : Apart (fb m0) 16 (addrOf ".LCPI648_0") 16 := by rw [zero]; exact fr_seen E (by decide) g1
    have a2 : Apart (fb m0) 16 (fb m0 + BitVec.ofNat 64 (13408 + 24 * j)) 24 := by
      have h := fr_apart E (o := 0) (n := 16) (o' := 13408 + 24 * j) (n' := 24) (by decide) (by omega) (.inl (by omega))
      rwa [← zero] at h
    have a3 : Apart (fb m0) 16 (fb m0 + BitVec.ofNat 64 (648 + 24 * j)) 24 := by
      have h := fr_apart E (o := 0) (n := 16) (o' := 648 + 24 * j) (n' := 24) (by decide) (by omega) (.inl (by omega))
      rwa [← zero] at h
    refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_pair.mpr (fr_apart E (by omega) (by omega) (.inr (by omega)))⟩⟩⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    · rcases hr with rfl | rfl | rfl | rfl
      · exact r0
      · exact ⟨g1.map, g1.noWrap⟩
      · exact fr_region E hk (by omega)
      · exact fr_region E hk (by omega)
    · rcases hr with rfl | rfl | rfl
      · exact a1
      · exact a2
      · exact a3
    · rcases hr with rfl | rfl
      · exact (fr_seen E (by omega) g1).symm
      · exact (fr_seen E (by omega) g1).symm
  have hwn : EsAt st.data.dmem (slot m0 openFrame 13400) cw := (h.bag.ranges _ List.mem_cons_self |>.mono (by rw [hl192])).es hcw
  have hwj : cw[j]'(by omega) = w := by show _ = cw.getD j 0; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have src : ∀ l : Fin 3, WordAt st.data.dmem (fb m0 + BitVec.ofNat 64 (13408 + 24 * j) + BitVec.ofNat 64 (8 * l.val)) 8 (w.limb l).lane.toNat := fun l ↦ by
    have := es_word hwn (i := j) (by omega) l
    rw [hwj, slot_off, ← fb_slot] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 13408 + 24 * j + 8 * l.val = 13400 + (24 * j + 8 * l.val) + 8 by omega]
    exact this
  have al3 : ∀ (x z : Nat) (d : Int), BitVec.ofNat 64 8 + BitVec.ofNat 64 x = BitVec.ofNat 64 z + BitVec.ofInt 64 d →
      BinOp.apply .add .W64 (BinOp.apply .add .W64 (fb m0 + BitVec.ofInt 64 8) (BitVec.ofNat 64 (24 * j))) (BitVec.ofNat 64 x) = fb m0 + BitVec.ofNat 64 (z + 24 * j) + BitVec.ofInt 64 d := fun x z d hd ↦ by
    have h := alias_add (fb m0) x (24 * j) z d hd
    rw [add64, BitVec.ofNat_add] at h
    rw [add64, add64, ← h]
    ac_rfl
  have e24 : BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j)) = BitVec.ofNat 64 (24 * (j + 1)) := by rw [add64, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
  have hev := sc_eval (env := l10.envAt k (gh m0 vs) st.data) (p := p) (w := w) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have leaf : ∀ st' cs stp, (⟨cs, v10.S0, stp⟩ : Leaf).Holds (l10.envAt k (gh m0 vs) st.data) k st' → reg st'.data .rcx = BitVec.ofNat 64 (24 * (j + 1)) ∧ Sc' (j + 1) st'.data ∧ TwoLanes st'.data .mm8 := fun st' cs stp hl ↦ by
    obtain ⟨b', hso⟩ := h.bag.leafF (ws' := ws) (fs' := [(13400, 4608)]) (wo := wo) E hP hl (n := 16) rfl (show v10.S0.reg .rsp = some (.ptr 0 8) by decide +kernel) [(3, 0, 24)] 640 5248 (by decide) (show writesWithin v10.S0 [(3, 0, 24)] = true by decide +kernel)
      (fun q hq r n hr ↦ by
        obtain rfl := List.mem_singleton.mp hq
        rw [hrs] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
        exact ⟨_, by omega, rfl, by simp only; omega, by simp only; omega⟩) (fun _ h ↦ h) (fun _ h ↦ h) hwo (by rw [hc]; rfl)
    have rg : ∀ (r : Reg64) (v : Sym) {x : BitVec 64}, v10.S0.reg r = some v → v.eval (l10.envAt k (gh m0 vs) st.data) = x → reg st'.data r = x := fun r v x h hx ↦ (hl.1.regs r v h).trans hx
    have hreg3 : (l10.regions (gh m0 vs))[3]? = some (fb m0 + BitVec.ofNat 64 (648 + 24 * j), 24) := rfl
    have ww : ∀ (o : Nat) (i : Nat) {x : BitVec 64}, hasWord l10 v10.S0 3 o (scW i) = true → (scW i).eval (l10.envAt k (gh m0 vs) st.data) = x → WordAt st'.data.dmem (fb m0 + BitVec.ofNat 64 (648 + 24 * j) + BitVec.ofNat 64 o) 8 x.toNat :=
      fun o i x h hx ↦ hx ▸ leaf_word hl.1 h hreg3
    have k0 := ww 0 0 (by decide +kernel) hev.1
    have k1 := ww 8 1 (by decide +kernel) hev.2.1
    have k2 := ww 16 2 (by decide +kernel) hev.2.2
    have hnew : EsAt st'.data.dmem (slot m0 openFrame (640 + 24 * j)) [p * w] := by
      have hs : slot m0 openFrame (640 + 24 * j) = fb m0 + BitVec.ofNat 64 (648 + 24 * j) := by rw [← fb_slot, show 640 + 24 * j + 8 = 648 + 24 * j by omega]
      rw [hs]
      refine ProverAsm.Bus.X64.LayoutTables.esAt_of_limbs (fr_region E b'.hold.kept (by omega)).2 fun l ↦ ?_
      match l with
      | 0 => exact ProverAsm.Bus.X64.usizeAt_of_wordAt k0 (lw0 (p * w)).isLt
      | 1 => exact ProverAsm.Bus.X64.usizeAt_of_wordAt k1 (lw1 (p * w)).isLt
      | 2 => exact ProverAsm.Bus.X64.usizeAt_of_wordAt k2 (lw2 (p * w)).isLt
    refine ⟨rg .rcx (.bin .add .W64 (.lit 24) (.var 20)) (by decide +kernel) e24, ⟨b', rg .r12 (.lit 1) (by decide +kernel) rfl, rg .r13 (.var 30) (by decide +kernel) rfl, rg .r14 (.var 31) (by decide +kernel) rfl,
      rg .rbp (.var 32) (by decide +kernel) rfl, rg .r15 (.lit 1) (by decide +kernel) rfl, ⟨_, _, _, hl.1.vregs .mm0 [.var 36, .var 37] (show v10.S0.vreg .mm0 = some _ by decide +kernel)⟩,
      ⟨_, _, _, hl.1.vregs .mm10 [.var 40, .var 41] (show v10.S0.vreg .mm10 = some _ by decide +kernel), rfl, rfl⟩, ⟨_, _, _, hl.1.vregs .mm1 [.var 42, .var 43] (show v10.S0.vreg .mm1 = some _ by decide +kernel), rfl, rfl⟩,
      ⟨_, _, _, hl.1.vregs .mm2 [.var 44, .var 45] (show v10.S0.vreg .mm2 = some _ by decide +kernel), rfl, rfl⟩, fun i hi ↦ ?_⟩, ⟨_, _, _, hl.1.vregs .mm8 [.var 46, .var 47] (show v10.S0.vreg .mm8 = some _ by decide +kernel)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · refine Eqs.es (fun t ht ↦ hso _ fun ⟨q, hq, r, n, hr, h1, h2⟩ ↦ ?_) (h.done i hi)
      have ht : t < 24 := ht
      obtain rfl := List.mem_singleton.mp hq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr : (l10.regions (gh m0 vs))[3]? = _))
      have h1 : (fb m0 + BitVec.ofNat 64 (648 + 24 * j)).toNat + 0 ≤ (slot m0 openFrame (640 + 24 * i) + BitVec.ofNat 64 t).toNat := h1
      rw [slot_off, ← fb_slot, fb_add E (by omega), fb_add E (by omega)] at h1
      omega
    · exact hnew
  refine list_walk E v10 hP hpc ⟨rsp_fb h.bag, hcx, rfl, h.r12, h.r13, h.r14, h.rbp, h.r15, trivial⟩ ⟨⟨rfl, g3⟩, ⟨rfl, g4⟩, ⟨rfl, src 0⟩, ⟨rfl, src 1⟩, ⟨rfl, src 2⟩, trivial⟩ ⟨rfl, trivial⟩
    ⟨al3 13400 13408 0 (by decide), al3 13408 13408 8 (by decide), al3 13416 13408 16 (by decide), al3 640 648 0 (by decide), al3 648 648 8 (by decide), al3 656 648 16 (by decide), trivial⟩
    ⟨vec_two u0 rfl rfl, vec_two u10 u10a.symm u10b.symm, vec_two u1 u1a.symm u1b.symm, vec_two u2 u2a.symm u2b.symm, trivial⟩ ⟨align_ok g2, trivial⟩ ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl ↦ .done _ (.inl ?_), fun st' hl ↦ .done _ (.inr ?_), trivial⟩
  · obtain ⟨g1, g2, -⟩ := leaf st' _ _ hl
    have ht := not_eq_test (x := BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j))) (y := BitVec.ofNat 64 4608) hl.2.1.1
    rw [e24] at ht
    have hn := of_decide_eq_true ht.symm
    rw [Ne, ofNat_inj (by omega) (by decide)] at hn
    exact ⟨by omega, hl.2.2, g1, g2⟩
  · obtain ⟨-, g2, g3⟩ := leaf st' _ _ hl
    have ht := not_eq_test (x := BinOp.apply .add .W64 (BitVec.ofNat 64 24) (BitVec.ofNat 64 (24 * j))) (y := BitVec.ofNat 64 4608) hl.2.1.1
    rw [e24] at ht
    have hn := Decidable.not_not.mp (of_decide_eq_false ht.symm)
    rw [ofNat_inj (by omega) (by decide)] at hn
    have e : j + 1 = 192 := by omega
    exact ⟨e, hl.2.2, e ▸ g2, g3⟩

/-- **All products**: the scaled weights are at 640. -/
theorem scale_all (E : Env') (hcw : EsAt d1 (slot m0 openFrame 13400) cw) (hl192 : cw.length = 192) (hwo : ws.map (·.1) = wo) (hc : clearOffs [(640, 5248)] wo = true) (hpc : st.pc = Host.addrOf (k + 1842))
    (hcx : reg st.data .rcx = BitVec.ofNat 64 (24 * 0)) (h : Sc' 0 st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1891) ∧ Sc' 192 st'.data ∧ TwoLanes st'.data .mm8 ∧ EsAt st'.data.dmem (slot m0 openFrame 640) (cw.map (p * ·))) st := by
  have loop : ∀ n j (st : MachineState), 192 - j = n → j < 192 → st.pc = Host.addrOf (k + 1842) → reg st.data .rcx = BitVec.ofNat 64 (24 * j) → Sc' j st.data →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 1891) ∧ Sc' 192 st'.data ∧ TwoLanes st'.data .mm8) st := by
    intro n
    induction n with
    | zero => exact fun j _ hn hj ↦ by omega
    | succ n ih => exact fun j st hn hj h1 h2 h3 ↦ (scale_step E hcw hl192 hwo hc hj h1 h2 h3).bind fun st' h ↦ h.elim (fun ⟨g1, g2, g3, g4⟩ ↦ ih (j + 1) st' (by omega) g1 g2 g3 g4) fun ⟨_, h⟩ ↦ .done _ h
  refine (loop 192 0 st rfl (by decide) hpc hcx h).mono fun st' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, ?_⟩
  refine ProverAsm.Bus.X64.TableInputs.esAt_of_elems ?_ fun i hi ↦ ?_
  · rw [List.length_map, hl192]
    exact (slot_map E h2.bag.hold.kept (o := 640) (n := 4608) (by decide)).2
  · rw [List.length_map] at hi
    have h := h2.done i (by omega)
    rw [slot_off]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at h
    rw [List.getElem_map]
    exact h

end

#guard_axioms sum_all
#guard_axioms to_scale
#guard_axioms scale_all

end

end ProverAsm.Whir.Open.Target
