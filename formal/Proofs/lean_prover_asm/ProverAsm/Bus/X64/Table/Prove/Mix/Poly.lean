module

public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
public import ProverAsm.Bus.X64.Table.Prove.Put
public import ProverX64V3Clmul.Field.Inv.Contract
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Mix.PolyWalks
import all ProverAsm.Bus.X64.Table.Prove.Mix.PolyWalks
import ProverAsm.Bus.X64.Table.Prove.Mix.PolyChecks
import ProverAsm.Commit.X64.StandardFrob
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The coefficients of a round's polynomial (2963 to the call at 3365)

`coef`: from the halved weights, the code computes the product `k * w`, the two values of the linear part, by the inverse of `zeta[m]` where it is not zero, and the four coefficients. It writes them, and the three that
are sent in a row at 1536.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.Field.Inv (InvPre InvPost invStack)
open ProverAsm.Statement.TranscriptTier (addScalarSym)
open ProverX64V3Clmul.Field.Powers (xr cl tableLanes gSpillLo gSpillHi lo64 hi64 eval_xr eval_cl_lo eval_cl_hi)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open LeanVM.Parameters (E K)

set_option Elab.async false

@[expose] public section

/-- The label of the inverse in `K`. -/
abbrev invSym : Label := "_RNvMNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field6gf2_64NtB2_3F643inv"

/-- The linear part's values at the ends, for `zeta[m] = z`: one is the message's sum `p`, the other follows from `A`. -/
def ends (z A p : E) : E × E := if z = 0 then (A, p) else (p, (A + (1 + z) * p) * z⁻¹)

/-- The quadratic part's sum and the linear part's values, summed. -/
def mid (z A p s : E) : E := (1 + z) * s + ((ends z A p).1 + (ends z A p).2)

/-- **What the coefficients are computed from**: the product `k` of the challenges, the sum `w` of the waiting tables, the claim `a`, the messages' sums `p` and `s`. -/
structure CoefIn (c : TCall) (k w a p s : E) (m : MachineData) : Prop where
  k : LowAt m.dmem (tf c.m0 1888) k
  w : SplitAt m.dmem (tf c.m0 1872) (tf c.m0 1272) w
  a : LowAt m.dmem (tf c.m0 192) a ∧ FW c m 256 (F192.ofE a).c2.toNat
  p : LowAt m.dmem (tf c.m0 384) p ∧ FW c m 480 (F192.ofE p).c2.toNat
  s : LowAt m.dmem (tf c.m0 1664) s ∧ FW c m 488 (F192.ofE s).c2.toNat
  ps : FW c m 440 (reg c.m0 .r8).toNat

/-- The ranges of the frame that this part writes. -/
def coefL : List (Nat × Nat) :=
  [(2048, 2064), (2080, 2096), (1296, 1304), (1984, 2000), (1536, 1632), (2016, 2024), (2400, 2416), (2432, 2440), (2336, 2352), (2368, 2376), (2304, 2312), (96, 112), (32, 48), (224, 240), (352, 368), (1120, 1136), (160, 176)]

/-- **The coefficients are in the frame**, at the call that sends the first. -/
structure CoefOut [Host] (c : TCall) (kc : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (h : Nat) (k w a p s z : E) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! addScalarSym
  ret : retOf st.data = Host.addrOf (kc + 3366)
  kept : KeptC c (depth c.m0 + 8) σ' lines own st.data
  stay : Stay c coefL own m st.data
  rdi : reg st.data .rdi = reg c.m0 .r8
  rsi : reg st.data .rsi = gf c.m0 1536
  r14 : reg st.data .r14 = reg c.m0 .r8
  zeta : reg st.data .r15 = (F192.ofE z).c0 ∧ reg st.data .r12 = (F192.ofE z).c1 ∧ reg st.data .rbx = (F192.ofE z).c2
  half : FW c st.data 1296 h
  kar : KarAt st.data.dmem (tf c.m0 1888) (tf c.m0 2048) (tf c.m0 2080) k
  h0 : SplitAt st.data.dmem (tf c.m0 1984) (tf c.m0 2016) ((1 + z) * (ends z (a + k * w) p).1)
  h1 : SplitAt st.data.dmem (tf c.m0 2400) (tf c.m0 2432) (a + mid z (a + k * w) p s)
  h2 : SplitAt st.data.dmem (tf c.m0 2336) (tf c.m0 2368) (s + mid z (a + k * w) p s)
  h3 : FW c st.data 2304 (F192.ofE s).c2.toNat
  s0 : EAt st.data.dmem (tf c.m0 1536) ((1 + z) * (ends z (a + k * w) p).1)
  s2 : EAt st.data.dmem (tf c.m0 1584) (s + mid z (a + k * w) p s)
  s3 : EAt st.data.dmem (tf c.m0 1608) s

end

/-! ## Values -/

section
variable [Kraken.Labels] (env : Env)

omit [Kraken.Labels] in
theorem reduce_words (u : F192Unreduced) : u.reduce = ⟨ProverAsm.Field.reduceHalves (lo64 u.d0) (hi64 u.d0), ProverAsm.Field.reduceHalves (lo64 u.d1) (hi64 u.d1), ProverAsm.Field.reduceHalves (lo64 u.d2) (hi64 u.d2)⟩ := by
  have h (p : BitVec 128) : ProverAsm.Field.reduce p = ProverAsm.Field.reduceHalves (lo64 p) (hi64 p) := by rw [reduce_eq_lanes, ProverAsm.Field.lane_zero, ProverAsm.Field.lane_one]
  rw [F192Unreduced.reduce_eq, h, h, h]

/-- **The limbs of a product**, and the first one by general registers. -/
theorem eval_pr (a b : Nat → Sym) : elt env (mulE a b) = mul (elt env a) (elt env b) ∧ (prN a b).eval env = (mul (elt env a) (elt env b)).c0 := by
  obtain ⟨l0, l1, l2⟩ := eval_m_lo env a b
  obtain ⟨h0, h1, h2⟩ := eval_m_hi env a b
  have e : mul (elt env a) (elt env b) = (mulUnreduced (elt env a) (elt env b)).reduce := rfl
  rw [e, reduce_words]
  have p0 : (pr0 a b).eval env = _ := eval_rdA env (eval_spX env _ _).1
  have p1 : (pr1 a b).eval env = _ := eval_rdA env (eval_spX env _ _).2
  have p2 : (pr2 a b).eval env = _ := eval_rdB env (eval_tqX env _)
  have pn : (prN a b).eval env = _ := eval_rdB env (eval_spX env _ _).1
  rw [l0, h0] at p0 pn
  rw [l1, h1] at p1
  rw [l2, h2] at p2
  refine ⟨?_, pn⟩
  show (⟨(pr0 a b).eval env, (pr1 a b).eval env, (pr2 a b).eval env⟩ : F192) = _
  rw [p0, p1, p2]

theorem eval_ba (a : Nat → Sym) (k : Sym) : (⟨(ba0 a k).eval env, (ba1 a k).eval env, (ba2 a k).eval env⟩ : F192) = mulBase (elt env a) (k.eval env) := by
  have e : mulBase (elt env a) (k.eval env) = (mulBaseUnreduced (elt env a) (k.eval env)).reduce := rfl
  have p0 : (ba0 a k).eval env = _ := eval_rdA env (eval_spX env _ _).1
  have p1 : (ba1 a k).eval env = _ := eval_rdA env (eval_spX env _ _).2
  have p2 : (ba2 a k).eval env = _ := eval_rdB env (eval_tqX env _)
  rw [e, reduce_words, mulBaseUnreduced_eq, p0, p1, p2]
  simp only [eval_cl_lo, eval_cl_hi]
  rfl

variable {env} {a b : Nat → Sym} {x y : E}

theorem elt_mul (ha : elt env a = F192.ofE x) (hb : elt env b = F192.ofE y) : elt env (mulE a b) = F192.ofE (x * y) := by
  rw [(eval_pr env a b).1, ha, hb, ← show (FieldE.mul (F192.ofE x) (F192.ofE y)).toE = x * y from toE_mul _ _]
  rfl

theorem elt_add (ha : elt env a = F192.ofE x) (hb : elt env b = F192.ofE y) : elt env (addE a b) = F192.ofE (x + y) := by
  obtain ⟨e0, e1, e2⟩ := limbs_add x y
  show (⟨(xr (a 0) (b 0)).eval env, (xr (a 1) (b 1)).eval env, (xr (a 2) (b 2)).eval env⟩ : F192) = ⟨(F192.ofE (x + y)).c0, (F192.ofE (x + y)).c1, (F192.ofE (x + y)).c2⟩
  rw [eval_xr, eval_xr, eval_xr]
  have h0 := congrArg F192.c0 ha; have h1 := congrArg F192.c1 ha; have h2 := congrArg F192.c2 ha
  have g0 := congrArg F192.c0 hb; have g1 := congrArg F192.c1 hb; have g2 := congrArg F192.c2 hb
  simp only [elt] at h0 h1 h2 g0 g1 g2
  rw [h0, h1, h2, g0, g1, g2, ← e0, ← e1, ← e2]

omit [Kraken.Labels] in
/-- The inverse of an element, as the code computes it. -/
theorem inv_eq (z : E) : F192.ofE z⁻¹ = mulBase (mul (F192.ofE z).frobenius (F192.ofE z).frobenius.frobenius) (inv64 (mul (F192.ofE z) (mul (F192.ofE z).frobenius (F192.ofE z).frobenius.frobenius)).c0) := by
  have h := toE_inv inv64 kOf_inv64 (F192.ofE z)
  rw [show (F192.ofE z).toE = z from rfl] at h
  rw [← h]
  rfl

end

section
variable [Host] {c : TCall} {kc : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} {st : MachineState} {k w a p s z : E}

omit [Host] in
theorem word8 {d : DataMem} {o v : Nat} : ProverAsm.Runtime.WordAt d (tf c.m0 o + 8#64) 8 v ↔ ProverAsm.Runtime.WordAt d (gf c.m0 (o + 8)) 8 v := by
  rw [gf_add]
  rfl

omit [Host] in
theorem word16 {d : DataMem} {o v : Nat} : ProverAsm.Runtime.WordAt d (tf c.m0 o + 16#64) 8 v ↔ ProverAsm.Runtime.WordAt d (gf c.m0 (o + 16)) 8 v := by
  rw [gf_add]
  rfl

omit [Host] in
theorem CoefIn.stay {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {m' : MachineData} (h : CoefIn c k w a p s m) (t : Stay c L bs m m')
    (hc : rangesClear L [(1888, 16), (1872, 16), (1272, 8), (192, 16), (256, 8), (384, 16), (480, 8), (1664, 16), (488, 8), (440, 8)] = true := by decide) : CoefIn c k w a p s m' := by
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(1888, 16), (1872, 16), (1272, 8), (192, 16), (256, 8), (384, 16), (480, 8), (1664, 16), (488, 8), (440, 8)]) ↦ t.same hc hr
  exact ⟨low_keep h.k (q (by decide)), split_keep h.w (q (by decide)) (q (by decide)), ⟨low_keep h.a.1 (q (by decide)), word_same h.a.2 (q (by decide))⟩, ⟨low_keep h.p.1 (q (by decide)), word_same h.p.2 (q (by decide))⟩,
    ⟨low_keep h.s.1 (q (by decide)), word_same h.s.2 (q (by decide))⟩, word_same h.ps (q (by decide))⟩

/-- **What the last walk leaves**, where the coefficients are those of `sentOk`. -/
theorem sent_out {A : Cut2} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} (H : HomeC c) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs) {lf : Leaf} {st' : MachineState}
    (hl : lf.Holds (A.envAt kc (gh c vs) st.data) kc st') {h0 h1 h2 : Nat → Sym} (ok : sentOk A lf.S h0 h1 h2 = true) {H0 H1 H2 : E} (e0 : elt (A.envAt kc (gh c vs) st.data) h0 = F192.ofE H0)
    (e1 : elt (A.envAt kc (gh c vs) st.data) h1 = F192.ofE H1) (e2 : elt (A.envAt kc (gh c vs) st.data) h2 = F192.ofE H2) (es : elt (A.envAt kc (gh c vs) st.data) (el 64) = F192.ofE s) :
    (reg st'.data .rdi = (A.envAt kc (gh c vs) st.data).vars 19 ∧ reg st'.data .rsi = gf c.m0 1536) ∧ SplitAt st'.data.dmem (tf c.m0 1984) (tf c.m0 2016) H0 ∧ SplitAt st'.data.dmem (tf c.m0 2400) (tf c.m0 2432) H1 ∧
      SplitAt st'.data.dmem (tf c.m0 2336) (tf c.m0 2368) H2 ∧ FW c st'.data 2304 (F192.ofE s).c2.toNat ∧ EAt st'.data.dmem (tf c.m0 1536) H0 ∧ EAt st'.data.dmem (tf c.m0 1584) H2 ∧ EAt st'.data.dmem (tf c.m0 1608) s := by
  simp only [sentOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, r1⟩, r2⟩, a0⟩, a1⟩, a2⟩, b0⟩, b1⟩, b2⟩, c0⟩, c1⟩, c2⟩, d0⟩, d1⟩, d2⟩, f0⟩, f1⟩, f2⟩, g0⟩, g1⟩, g2⟩, g3⟩ := ok
  have wd := fun {o : Nat} {v : Sym} (x : wordX dp A lf.S o v = true) ↦ wordX_of H hrs hl x
  have x0 := congrArg F192.c0 e0; have x1 := congrArg F192.c1 e0; have x2 := congrArg F192.c2 e0
  have y0 := congrArg F192.c0 e1; have y1 := congrArg F192.c1 e1; have y2 := congrArg F192.c2 e1
  have z0 := congrArg F192.c0 e2; have z1 := congrArg F192.c1 e2; have z2 := congrArg F192.c2 e2
  have t0 := congrArg F192.c0 es; have t1 := congrArg F192.c1 es; have t2 := congrArg F192.c2 es
  simp only [elt] at x0 x1 x2 y0 y1 y2 z0 z1 z2 t0 t1 t2
  have a0 := wd a0; have a1 := wd a1; have a2 := wd a2; have b0 := wd b0; have b1 := wd b1; have b2 := wd b2; have c0 := wd c0; have c1 := wd c1; have c2 := wd c2
  have d0 := wd d0; have d1 := wd d1; have d2 := wd d2; have f0 := wd f0; have f1 := wd f1; have f2 := wd f2; have g0 := wd g0; have g1 := wd g1; have g2 := wd g2; have g3 := wd g3
  rw [x0] at a0 b0; rw [x1] at a1 b1; rw [x2] at a2 b2
  rw [y0] at c0; rw [y1] at c1; rw [y2] at c2
  rw [z0] at d0 f0; rw [z1] at d1 f1; rw [z2] at d2 f2
  rw [show (Sym.var 64) = el 64 0 from rfl, t0] at g1
  rw [show (Sym.var 65) = el 64 1 from rfl, t1] at g2
  rw [show (Sym.var 66) = el 64 2 from rfl, t2] at g0 g3
  exact ⟨⟨hl.1.regs _ _ r1, (hl.1.regs _ _ r2).trans (frame_ptr H hrs 1536)⟩, ⟨⟨a0, word8.mpr a1⟩, a2⟩, ⟨⟨c0, word8.mpr c1⟩, c2⟩, ⟨⟨d0, word8.mpr d1⟩, d2⟩, g0, ⟨b0, word8.mpr b1, word16.mpr b2⟩, ⟨f0, word8.mpr f1, word16.mpr f2⟩,
    ⟨g1, word8.mpr g2, word16.mpr g3⟩⟩

/-! ## The steps -/

/-- The ghosts of a template, by their numbers. -/
def vsOf (f : Nat → BitVec 64) : List (BitVec 64) := (List.range 80).map fun j ↦ f (19 + j)

/-- **Inside this part**, at directive `i`: `m` is the state at its start. -/
structure At1 (c : TCall) (kc : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) (i : Nat) (X : MachineData → Prop) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kc + i)
  kept : KeptC c (depth c.m0) σ' lines own st.data
  stay : Stay c coefL own m st.data
  rbp : reg st.data .rbp = rspOf c.m0 - 8#64
  val : X st.data

/-- The table of the reduction, in the image. -/
theorem nib_word (he : Entry c) (H : HomeC c) {f : Nat} (hk : KeptC c f σ' lines own m) :
    (Seen c.S c.m0 m.dmem (addrOf ".LCPI336_5", 16) ∧ ∃ n, 16 ≤ n ∧ (addrOf ".LCPI336_5", n) ∈ inputs c ++ consts) ∧
      (ByteWord m.dmem (addrOf ".LCPI336_5" + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 gSpillLo) ∧ ByteWord m.dmem (addrOf ".LCPI336_5" + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 gSpillHi)) ∧
      ((addrOf ".LCPI336_5" + BitVec.ofInt 64 0) &&& 15#64).toNat < 1 := by
  obtain ⟨w0, -⟩ := he.const H hk (l := ".LCPI336_5") (o := 0) (v := BitVec.ofNat 64 gSpillLo) (by decide +kernel)
  obtain ⟨w1, n, hn, hm⟩ := he.const H hk (l := ".LCPI336_5") (o := 8) (v := BitVec.ofNat 64 gSpillHi) (by decide +kernel)
  have ht : (".LCPI336_5", reduceNibbles) ∈ tableRodata := by simp [tableRodata, tableConsts]
  have ha : (addrOf ".LCPI336_5").toNat % tableAlign ".LCPI336_5" = 0 := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ ht).1.2
  have e : tableAlign ".LCPI336_5" = 16 := by decide +kernel
  rw [e] at ha
  refine ⟨⟨he.const_seen H hk hm hn (by decide), n, hn, hm⟩, ⟨w0, w1⟩, ?_⟩
  rw [show addrOf ".LCPI336_5" + BitVec.ofInt 64 0 = addrOf ".LCPI336_5" from BitVec.add_zero _, BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.lt_one_iff.mpr ha

/-- What is known after the first product: `A` in a register but for its last limb, which lacks the claim's. -/
structure Mixed (c : TCall) (h : Nat) (k w a z : E) (m' : MachineData) : Prop where
  r13 : reg m' .r13 = (F192.ofE (k * w)).c2
  acc : V2 m' .mm15 (F192.ofE (a + k * w)).c0 (F192.ofE (a + k * w)).c1
  r14 : reg m' .r14 = (F192.ofE (1 + z)).c0
  r15 : reg m' .r15 = (F192.ofE z).c0
  r12 : reg m' .r12 = (F192.ofE z).c1
  rdx : reg m' .rdx = (F192.ofE z).c2
  mm9 : V2 m' .mm9 (F192.ofE z).c2 ((F192.ofE (1 + z)).c0 ^^^ (F192.ofE z).c1)
  mm0 : V2 m' .mm0 (F192.ofE z).c2 0
  tab : V2 m' .mm10 (BitVec.ofNat 64 gSpillLo) (BitVec.ofNat 64 gSpillHi)
  half : FW c m' 1296 h
  kar : KarAt m'.dmem (tf c.m0 1888) (tf c.m0 2048) (tf c.m0 2080) k

omit [Host] in
theorem one_add (z : E) : (F192.ofE (1 + z)).c0 = (F192.ofE z).c0 ^^^ 1#64 ∧ (F192.ofE (1 + z)).c1 = (F192.ofE z).c1 ∧ (F192.ofE (1 + z)).c2 = (F192.ofE z).c2 := by
  obtain ⟨e0, e1, e2⟩ := limbs_add 1 z
  obtain ⟨o0, o1, o2⟩ := limbs_one
  rw [e0, e1, e2, o0, o1, o2]
  exact ⟨BitVec.xor_comm _ _, BitVec.zero_xor, BitVec.zero_xor⟩

/-- **The first product** (2963), to the branch on `zeta[m]`. -/
theorem mix_step (he : Entry c) (H : HomeC c) (hp : Placed tableCode kc) (hpc : st.pc = Host.addrOf (kc + 2963)) (hk : KeptC c (depth c.m0) σ' lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64)
    (h15 : reg st.data .r15 = (F192.ofE k).c2) {h : Nat} (hax : reg st.data .rax = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) {zp : BitVec 64} (h11 : reg st.data .r11 = zp) {v L : Nat} (hv : FW c st.data 1920 v) (hL : FW c st.data 672 L) (hlt : v < L)
    (hin : CoefIn c k w a p s st.data) {r : BitVec 64 × Nat} (hr : r ∈ inputs c ++ consts) {o : Nat} (ho : o + 24 ≤ r.2) (hzp : zp = off r.1 o) (hze : EAt st.data.dmem zp z) :
    Eventually (step1 Host.exe) (fun st' ↦ (z = 0 ∧ At1 c kc σ' lines own st.data 3245 (Mixed c h k w a z) st') ∨ (z ≠ 0 ∧ At1 c kc σ' lines own st.data 3033 (Mixed c h k w a z) st')) st := by
  obtain ⟨⟨n1, -⟩, ⟨n2, n3⟩, n4⟩ := nib_word he H hk
  have hzs : Seen c.S c.m0 st.data.dmem (zp, 24) := hzp ▸ (he.ro_seen H hk hr (by omega)).1.part ho (by decide)
  let vs := vsOf fun i ↦ match i with
    | 19 => addrOf ".LCPI336_5" | 20 => BitVec.ofNat 64 h | 23 => zp | 21 => BitVec.ofNat 64 v | 22 => BitVec.ofNat 64 L | 40 => (F192.ofE k).c0 | 41 => (F192.ofE k).c1 | 42 => (F192.ofE k).c2 | 43 => (F192.ofE w).c0 | 44 => (F192.ofE w).c1 | 45 => (F192.ofE w).c2
    | 46 => (F192.ofE a).c0 | 47 => (F192.ofE a).c1 | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | _ => 0
  let env := mixT.envAt kc (gh c vs) st.data
  have hrs : mixT.regions (gh c vs) = frameReg c.m0 :: [(addrOf ".LCPI336_5", 16), (zp, 24)] := rfl
  have vlt : v < 2 ^ 64 := hv.2 ▸ wordOf_lt_pow _ _ 8
  have Llt : L < 2 ^ 64 := hL.2 ▸ wordOf_lt_pow _ _ 8
  have e0 : a + k * w = k * w + a := add_comm _ _
  have eM : elt env (mulE (el 40) (el 43)) = F192.ofE (k * w) := elt_mul rfl rfl
  obtain ⟨q0, q1, -⟩ := limbs_add (k * w) a
  obtain ⟨o0, o1, o2⟩ := one_add z
  have ok := mix_ok
  simp only [mixOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩, s14⟩, s15⟩ := ok
  have both : ∀ {st' : MachineState} {lf : Leaf}, lf.S = wMix.S1 → lf.Holds env kc st' → Stay c [(2048, 2064), (2080, 2096), (1296, 1304)] own st.data st'.data → Mixed c h k w a z st'.data := fun {st' lf} e hl t ↦ by
    have hM := hl.1
    have wd := fun {o : Nat} {v : Sym} (x : wordX dp mixT lf.S o v = true) ↦ wordX_of H hrs hl x
    rw [e] at hM wd
    have x0 : (pr0 (el 40) (el 43)).eval env = _ := congrArg F192.c0 eM
    have x1 : (pr1 (el 40) (el 43)).eval env = _ := congrArg F192.c1 eM
    have x2 : (pr2 (el 40) (el 43)).eval env = _ := congrArg F192.c2 eM
    have v15 := twoX_of hM s3
    have v9 := twoX_of hM s4
    have k0 := wd s11; have k1 := wd s12; have k2 := wd s13; have k3 := wd s14
    rw [eval_xr, eval_xr, x0, x1] at v15
    rw [eval_xr, eval_xr] at v9
    rw [eval_xr] at k1 k2 k3
    refine ⟨(regX_of hM s2).trans x2, ?_, ((regX_of hM s7).trans (eval_xr _ _ _)).trans o0.symm, hM.regs _ _ s8, hM.regs _ _ s9, hM.regs _ _ s10, ?_, twoX_of hM s5, twoX_of hM s6, ?_,
      ⟨⟨low_keep hin.k (t.same (rs := [(1888, 16)]) (by decide) (by decide)), k0⟩, word8.mpr k1, k2, word8.mpr k3⟩⟩
    · rw [e0, q0, q1]; exact v15
    · rw [o0]; exact v9
    · have := wd s15
      rwa [show (Sym.var 20).eval env = BitVec.ofNat 64 h from rfl, ofNat_word hh] at this
  have ult : CmpOp.ult.apply .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 L) = true := by
    rw [ult64, ofNat_word vlt, ofNat_word Llt]
    exact decide_eq_true hlt
  have orz : CmpOp.eq.apply .W64 (BinOp.or.apply .W64 (BinOp.or.apply .W64 (F192.ofE z).c1 (F192.ofE z).c0) (F192.ofE z).c2) (BitVec.ofNat 64 0) = decide (z = 0) := by
    have or64 : ∀ x y : BitVec 64, BinOp.or.apply .W64 x y = x ||| y := fun x y ↦ by
      show BitVec.setWidth 64 (BitVec.setWidth 64 x ||| BitVec.setWidth 64 y) = _
      simp only [BitVec.setWidth_eq]
    rw [or64, or64, eq64]
    refine decide_eq_decide.mpr ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx]; decide⟩
    have hx : (F192.ofE z).c1 ||| (F192.ofE z).c0 ||| (F192.ofE z).c2 = 0#64 := hx
    obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.mp hx
    obtain ⟨h1, h0⟩ := BitVec.or_eq_zero_iff.mp h1
    have : F192.ofE z = F192.ofE 0 := by
      show (⟨(F192.ofE z).c0, (F192.ofE z).c1, (F192.ofE z).c2⟩ : F192) = ⟨0#64, 0#64, 0#64⟩
      rw [h0, h1, h2]
    exact congrArg F192.toE this
  have hq : QuietAt wMix.S1 8 [(2048, 2064), (2080, 2096), (1296, 1304)] = true := s1
  have sub : ∀ r ∈ [(2048, 2064), (2080, 2096), (1296, 1304)], r ∈ coefL := by decide
  have ze := hze
  refine table_walk_of H hk hbp hp wMix hrs ⟨n1, hzs, trivial⟩ ⟨⟨.inl rfl, trivial⟩, trivial, trivial⟩ hpc rfl ⟨h15, h11.trans (add_ofInt_zero _).symm, hax, trivial⟩
    ⟨frame_in H hrs (.ofNat hv), frame_in H hrs (.ofNat hL), frame_in H hrs (.of hin.k.1 rfl), frame_in H hrs (.of (word8.mp hin.k.2) rfl), frame_in H hrs (.of hin.w.1.1 rfl), frame_in H hrs (.of (word8.mp hin.w.1.2) rfl), frame_in H hrs (.of hin.w.2 rfl),
      frame_in H hrs (.of hin.a.1.1 rfl), frame_in H hrs (.of (word8.mp hin.a.1.2) rfl), n2, n3, .of (by show ProverAsm.Runtime.WordAt _ (zp + BitVec.ofNat 64 0) 8 _; rw [show zp + BitVec.ofNat 64 0 = zp from BitVec.add_zero _]; exact ze.1) rfl, .of ze.2.1 rfl, .of ze.2.2 rfl, trivial⟩
    ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun q hq ↦ ?_) ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(1296, 1304)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ _ _ ↦ ?_⟩, ⟨8, _, depth c.m0, hq, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ (.inl ?_)⟩, ⟨8, _, depth c.m0, hq, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ (.inr ?_)⟩, trivial⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact frame_bounds H hrs (bs := [(1888, 16), (1872, 16), (2080, 16), (2048, 16), (192, 16)]) (by decide) q hq
    · rw [List.mem_singleton.mp hq]; exact n4
  · have hc : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 v) (BitVec.ofNat 64 L)) = true := hl1.2.1.1
    rw [ult] at hc
    cases hc
  · have hc : CmpOp.eq.apply .W64 (BinOp.or.apply .W64 (BinOp.or.apply .W64 (F192.ofE z).c1 (F192.ofE z).c0) (F192.ofE z).c2) (BitVec.ofNat 64 0) = true := hl1.2.1.1
    rw [orz] at hc
    exact ⟨of_decide_eq_true hc, hl1.2.2, k1, t1.more sub, t1.rbp.trans hbp, both rfl hl1 t1⟩
  · have hc : CmpOp.eq.apply .W64 (BinOp.or.apply .W64 (BinOp.or.apply .W64 (F192.ofE z).c1 (F192.ofE z).c0) (F192.ofE z).c2) (BitVec.ofNat 64 0) = false := hl1.2.1.1
    rw [orz] at hc
    exact ⟨of_decide_eq_false hc, hl1.2.2, k1, t1.more sub, t1.rbp.trans hbp, both rfl hl1 t1⟩

/-! ### `zeta[m]` is zero -/

/-- The words of `polyW` in the frame. -/
theorem polyW_in {A : Cut2} {vs : List (BitVec 64)} {rs : List (BitVec 64 × Nat)} (H : HomeC c) (hrs : A.regions (gh c vs) = frameReg c.m0 :: rs) (hin : CoefIn c k w a p s st.data)
    (hv : (A.envAt kc (gh c vs) st.data).vars 19 = reg c.m0 .r8 ∧ elt (A.envAt kc (gh c vs) st.data) (el 46) = F192.ofE a ∧ elt (A.envAt kc (gh c vs) st.data) (el 60) = F192.ofE p ∧ elt (A.envAt kc (gh c vs) st.data) (el 64) = F192.ofE s) :
    AllOf (fun w : Write ↦ ByteWord st.data.dmem ((A.envAt kc (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (A.envAt kc (gh c vs) st.data))) polyW := by
  obtain ⟨v19, va, vp, vs'⟩ := hv
  have wv := fun {o : Nat} {x : BitVec 64} {y : Sym} (hw : FW c st.data o x.toNat) (e : y.eval (A.envAt kc (gh c vs) st.data) = x) ↦ frame_in (A := A) (k := kc) (st := st) H hrs (.of hw (congrArg BitVec.toNat e))
  exact ⟨wv hin.a.2 (congrArg F192.c2 va), wv hin.a.1.1 (congrArg F192.c0 va), wv (word8.mp hin.a.1.2) (congrArg F192.c1 va), wv hin.p.2 (congrArg F192.c2 vp), wv hin.s.2 (congrArg F192.c2 vs'), wv hin.p.1.1 (congrArg F192.c0 vp),
    wv (word8.mp hin.p.1.2) (congrArg F192.c1 vp), wv hin.s.1.1 (congrArg F192.c0 vs'), wv (word8.mp hin.s.1.2) (congrArg F192.c1 vs'), wv hin.ps v19, trivial⟩

/-- **The coefficients, where `zeta[m]` is zero** (3245). -/
theorem zero_step (H : HomeC c) (hp : Placed tableCode kc) {h : Nat} (hz : z = 0) (M : At1 c kc σ' lines own m 3245 (Mixed c h k w a z) st) (hin : CoefIn c k w a p s st.data) :
    Eventually (step1 Host.exe) (CoefOut c kc σ' lines own h k w a p s z m) st := by
  have V := M.val
  obtain ⟨o0, o1, o2⟩ := one_add z
  have z1 : (F192.ofE z).c1 = 0#64 := by rw [hz]; rfl
  have z2 : (F192.ofE z).c2 = 0#64 := by rw [hz]; rfl
  let A := a + k * w
  let vs := vsOf fun i ↦ match i with
    | 19 => reg c.m0 .r8 | 46 => (F192.ofE a).c0 | 47 => (F192.ofE a).c1 | 48 => (F192.ofE a).c2 | 50 => (F192.ofE (1 + z)).c0 | 51 => (F192.ofE z).c1 | 53 => (F192.ofE z).c0 | 56 => (F192.ofE A).c0 | 57 => (F192.ofE A).c1 | 58 => (F192.ofE (k * w)).c2
    | 60 => (F192.ofE p).c0 | 61 => (F192.ofE p).c1 | 62 => (F192.ofE p).c2 | 64 => (F192.ofE s).c0 | 65 => (F192.ofE s).c1 | 66 => (F192.ofE s).c2 | _ => 0
  let env := zeroT.envAt kc (gh c vs) st.data
  have hrs : zeroT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have ep : elt env (el 60) = F192.ofE p := rfl
  have es : elt env (el 64) = F192.ofE s := rfl
  have ea : elt env (el 46) = F192.ofE a := rfl
  have ee : elt env e0 = F192.ofE (1 + z) := by
    show (⟨(F192.ofE (1 + z)).c0, (F192.ofE z).c1, 0#64⟩ : F192) = ⟨(F192.ofE (1 + z)).c0, (F192.ofE (1 + z)).c1, (F192.ofE (1 + z)).c2⟩
    rw [o1, o2, z2]
  have eA : elt env A0 = F192.ofE A := by
    obtain ⟨-, -, q2⟩ := limbs_add a (k * w)
    show (⟨(F192.ofE A).c0, (F192.ofE A).c1, (xr (.var 58) (.var 48)).eval env⟩ : F192) = ⟨(F192.ofE A).c0, (F192.ofE A).c1, (F192.ofE (a + k * w)).c2⟩
    rw [q2, eval_xr, BitVec.xor_comm]
    rfl
  have en : ends z A p = (A, p) := ite_eq_left hz
  have em : elt env (hs e0 A0 pV) = F192.ofE (mid z A p s) := by
    unfold mid
    rw [en]
    exact elt_add (elt_mul ee es) (elt_add eA ep)
  have ok := zero_ok
  simp only [zeroOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := ok
  have vec : ∀ q ∈ zeroT.vregs, VecOk env q.2 (st.data.zmms.get512 q.1) := fun q hq ↦ mem_of_allOf (P := fun p : RegMm × List Sym ↦ VecOk env p.2 (st.data.zmms.get512 p.1)) (l := zeroT.vregs)
    ⟨V.acc.vecOk rfl rfl, V.mm9.vecOk (by rw [z2]; rfl) (eval_xr _ _ _), V.tab.vecOk rfl rfl, trivial⟩ hq
  have sub : ∀ r ∈ sentL, r ∈ coefL := by decide
  refine table_walk H M.kept M.rbp hp wZero hrs trivial trivial M.pc rfl ⟨V.rdx.trans z2, V.r14, V.r12, V.r13, V.r15, trivial⟩ (polyW_in H hrs hin ⟨rfl, ea, ep, es⟩) trivial trivial vec (bs := polyB) rfl (by decide)
    ⟨rfl, trivial⟩ (Reaches.refl _) ⟨⟨0, sentL, depth c.m0 + 8, s1, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ ?_⟩, trivial⟩
  obtain ⟨⟨r1, r2⟩, h0, h1, h2, h3, g0, g2, g3⟩ := sent_out (s := s) H hrs hl1 s6 (elt_mul ee eA) (elt_add ea em) (elt_add es em) es
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) ↦ t1.same (rs := [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) (by decide) hr
  refine ⟨hl1.2.2.1, hl1.2.2.2, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id (sub r), r1, r2, tmpl_reg hl1 s5, ⟨tmpl_reg hl1 s2, tmpl_reg hl1 s3, (tmpl_reg hl1 s4).trans z2.symm⟩, word_same V.half (q (by decide)),
    kar_keep V.kar (q (by decide)) (q (by decide)) (q (by decide)), ?_, h1, h2, h3, ?_, g2, g3⟩
  all_goals rw [show ends z (a + k * w) p = (A, p) from en]
  exacts [h0, g0]

/-! ### `zeta[m]` is not zero -/

/-- The registers and words that go through the division. -/
structure Thru (c : TCall) (h : Nat) (k w a z : E) (m' : MachineData) : Prop where
  r13 : reg m' .r13 = (F192.ofE (k * w)).c2
  r14 : reg m' .r14 = (F192.ofE (1 + z)).c0
  r15 : reg m' .r15 = (F192.ofE z).c0
  r12 : reg m' .r12 = (F192.ofE z).c1
  rbx : reg m' .rbx = (F192.ofE z).c2
  acc : LowAt m'.dmem (tf c.m0 32) (a + k * w)
  s224 : FW c m' 224 (F192.ofE z).c2.toNat ∧ FW c m' 232 ((F192.ofE (1 + z)).c0 ^^^ (F192.ofE z).c1).toNat
  s96 : FW c m' 96 (F192.ofE z).c1.toNat ∧ FW c m' 104 (0#64 : BitVec 64).toNat
  s352 : FW c m' 352 (F192.ofE z).c2.toNat ∧ FW c m' 360 (F192.ofE z).c2.toNat
  half : FW c m' 1296 h
  kar : KarAt m'.dmem (tf c.m0 1888) (tf c.m0 2048) (tf c.m0 2080) k

/-- The product of the conjugates. -/
abbrev conj (z : E) : F192 := mul (F192.ofE z).frobenius (F192.ofE z).frobenius.frobenius

omit [Host] in
theorem Thru.stay {h : Nat} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)} {m m' : MachineData} (V : Thru c h k w a z m) (t : Stay c L bs m m') (hr : ∀ r ∈ [Reg64.r13, .r14, .r15, .r12, .rbx], reg m' r = reg m r)
    (hc : rangesClear L [(32, 16), (224, 8), (232, 8), (96, 8), (104, 8), (352, 8), (360, 8), (1296, 8), (1888, 16), (2048, 16), (2080, 16)] = true := by decide) : Thru c h k w a z m' := by
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(32, 16), (224, 8), (232, 8), (96, 8), (104, 8), (352, 8), (360, 8), (1296, 8), (1888, 16), (2048, 16), (2080, 16)]) ↦ t.same hc hr
  exact ⟨(hr _ (by simp)).trans V.r13, (hr _ (by simp)).trans V.r14, (hr _ (by simp)).trans V.r15, (hr _ (by simp)).trans V.r12, (hr _ (by simp)).trans V.rbx, low_keep V.acc (q (by decide)),
    ⟨word_same V.s224.1 (q (by decide)), word_same V.s224.2 (q (by decide))⟩, ⟨word_same V.s96.1 (q (by decide)), word_same V.s96.2 (q (by decide))⟩, ⟨word_same V.s352.1 (q (by decide)), word_same V.s352.2 (q (by decide))⟩,
    word_same V.half (q (by decide)), kar_keep V.kar (q (by decide)) (q (by decide)) (q (by decide))⟩

/-- After the product of the conjugates. -/
structure Conj (c : TCall) (h : Nat) (k w a z : E) (m' : MachineData) : Prop where
  thru : Thru c h k w a z m'
  rsi : reg m' .rsi = (conj z).c2
  mm6 : V2 m' .mm6 (conj z).c0 (conj z).c1
  mm1 : V2 m' .mm1 (F192.ofE z).c0 0
  mm2 : V2 m' .mm2 (F192.ofE z).c0 (F192.ofE z).c1
  mm0 : V2 m' .mm0 (F192.ofE z).c2 0
  mm3 : V2 m' .mm3 ((F192.ofE z).c0 ^^^ (F192.ofE z).c2) ((F192.ofE z).c1 ^^^ (F192.ofE z).c2)
  tab : V2 m' .mm10 (BitVec.ofNat 64 gSpillLo) (BitVec.ofNat 64 gSpillHi)

theorem norm_step (H : HomeC c) (hp : Placed tableCode kc) {h : Nat} (M : At1 c kc σ' lines own m 3033 (Mixed c h k w a z) st) :
    Eventually (step1 Host.exe) (At1 c kc σ' lines own m 3093 (Conj c h k w a z)) st := by
  have V := M.val
  let vs := vsOf fun i ↦ match i with
    | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | 53 => (F192.ofE (1 + z)).c0 | 56 => (F192.ofE (a + k * w)).c0 | 57 => (F192.ofE (a + k * w)).c1 | 58 => (F192.ofE (k * w)).c2 | _ => 0
  let env := normT.envAt kc (gh c vs) st.data
  have hrs : normT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have ok := norm_ok
  simp only [normOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩, w0⟩, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := ok
  have vec : ∀ q ∈ normT.vregs, VecOk env q.2 (st.data.zmms.get512 q.1) := fun q hq ↦ mem_of_allOf (P := fun p : RegMm × List Sym ↦ VecOk env p.2 (st.data.zmms.get512 p.1)) (l := normT.vregs)
    ⟨V.acc.vecOk rfl rfl, V.mm9.vecOk rfl (eval_xr _ _ _), V.tab.vecOk rfl rfl, fun j hj ↦ (V.mm0 j hj).trans (match j with | 0 => rfl | 1 => rfl | _ + 2 => rfl), trivial⟩ hq
  have sub : ∀ r ∈ [(32, 48), (224, 240), (96, 112), (352, 368)], r ∈ coefL := by decide
  have eC : elt env (mulE (l3 (.var 50) (.var 52) (xr (.var 51) (.var 52))) (l3 (.var 50) (xr (.var 51) (.var 52)) (.var 51))) = conj z := by
    rw [(eval_pr env _ _).1]
    have e1 : elt env (l3 (.var 50) (.var 52) (xr (.var 51) (.var 52))) = (F192.ofE z).frobenius := by
      show (⟨(F192.ofE z).c0, (F192.ofE z).c2, (xr (.var 51) (.var 52)).eval env⟩ : F192) = _
      rw [eval_xr]; rfl
    have e2 : elt env (l3 (.var 50) (xr (.var 51) (.var 52)) (.var 51)) = (F192.ofE z).frobenius.frobenius := by
      show (⟨(F192.ofE z).c0, (xr (.var 51) (.var 52)).eval env, (F192.ofE z).c1⟩ : F192) = ⟨(F192.ofE z).c0, (F192.ofE z).c1 ^^^ (F192.ofE z).c2, (F192.ofE z).c2 ^^^ ((F192.ofE z).c1 ^^^ (F192.ofE z).c2)⟩
      rw [eval_xr, BitVec.xor_comm (F192.ofE z).c1 (F192.ofE z).c2, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.xor_comm]
      rfl
    rw [e1, e2]
  refine table_walk H M.kept M.rbp hp wNorm hrs trivial trivial M.pc rfl ⟨V.r15, V.r12, V.rdx, V.r14, V.r13, trivial⟩ trivial trivial trivial vec (bs := [(32, 16), (224, 16), (96, 16), (352, 16)]) rfl (by decide)
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, _, depth c.m0, s1, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ ?_⟩, trivial⟩
  have wd := fun {o : Nat} {v : Sym} (x : wordX dp normT wNorm.S0 o v = true) ↦ wordX_of H hrs hl1 x
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) ↦ t1.same (rs := [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) (by decide) hr
  have v6 := twoX_of hl1.1 s7
  have v3 := twoX_of hl1.1 s12
  have w3 := wd w3
  rw [eval_xr] at w3
  rw [eval_xr, eval_xr] at v3
  refine ⟨hl1.2.2, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id (sub r), t1.rbp.trans M.rbp,
    ⟨tmpl_reg hl1 s6, tmpl_reg hl1 s5, tmpl_reg hl1 s2, tmpl_reg hl1 s3, tmpl_reg hl1 s4, ⟨wd w0, word8.mpr (wd w1)⟩, ⟨wd w2, w3⟩, ⟨wd w4, wd w5⟩, ⟨wd w6, wd w7⟩, word_same V.half (q (by decide)), kar_keep V.kar (q (by decide)) (q (by decide)) (q (by decide))⟩,
    (regX_of hl1.1 s8).trans (congrArg F192.c2 eC), ?_, twoX_of hl1.1 s9, twoX_of hl1.1 s10, twoX_of hl1.1 s11, v3, twoX_of hl1.1 s13⟩
  rw [show (conj z).c0 = _ from (congrArg F192.c0 eC).symm, show (conj z).c1 = _ from (congrArg F192.c1 eC).symm]
  exact v6

/-- **At the call of `F64::inv`**, the product of the conjugates saved. -/
structure AtInv (c : TCall) (kc : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) (h : Nat) (k w a z : E) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! invSym
  ret : retOf st.data = Host.addrOf (kc + 3118)
  kept : KeptC c (depth c.m0 + 8) σ' lines own st.data
  stay : Stay c coefL own m st.data
  rbp : reg st.data .rbp = rspOf c.m0 - 8#64
  thru : Thru c h k w a z st.data
  rdi : reg st.data .rdi = (mul (F192.ofE z) (conj z)).c0
  s160 : FW c st.data 160 (conj z).c0.toNat ∧ FW c st.data 168 (conj z).c1.toNat
  s1120 : FW c st.data 1120 (conj z).c2.toNat ∧ FW c st.data 1128 (0#64 : BitVec 64).toNat

theorem conj_step (H : HomeC c) (hp : Placed tableCode kc) {h : Nat} (M : At1 c kc σ' lines own m 3093 (Conj c h k w a z) st) : Eventually (step1 Host.exe) (AtInv c kc σ' lines own m h k w a z) st := by
  have V := M.val
  let vs := vsOf fun i ↦ match i with
    | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | 53 => (F192.ofE (1 + z)).c0 | 58 => (F192.ofE (k * w)).c2 | 70 => (conj z).c0 | 71 => (conj z).c1 | 72 => (conj z).c2 | _ => 0
  let env := conjT.envAt kc (gh c vs) st.data
  have hrs : conjT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have ok := conj_ok
  simp only [conjOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, w0⟩, w1⟩, w2⟩, w3⟩ := ok
  have one : ∀ {r : RegMm} {x : BitVec 64} {y : Sym}, V2 st.data r x 0 → y.eval env = x → VecOk env [y] (st.data.zmms.get512 r) := fun {r x y} hv e j hj ↦ (hv j hj).trans (match j with | 0 => e.symm | 1 => rfl | _ + 2 => rfl)
  have vec : ∀ q ∈ conjT.vregs, VecOk env q.2 (st.data.zmms.get512 q.1) := fun q hq ↦ mem_of_allOf (P := fun p : RegMm × List Sym ↦ VecOk env p.2 (st.data.zmms.get512 p.1)) (l := conjT.vregs)
    ⟨V.mm6.vecOk rfl rfl, one V.mm1 rfl, V.mm2.vecOk rfl rfl, one V.mm0 rfl, V.mm3.vecOk (eval_xr _ _ _) (eval_xr _ _ _), V.tab.vecOk rfl rfl, trivial⟩ hq
  have sub : ∀ r ∈ [(1120, 1136), (160, 176)], r ∈ coefL := by decide
  have T := V.thru
  refine table_walk H M.kept M.rbp hp wConj hrs trivial trivial M.pc rfl ⟨T.r15, T.r12, T.rbx, T.r14, T.r13, V.rsi, trivial⟩ trivial trivial trivial vec (bs := [(1120, 16), (160, 16)]) rfl (by decide)
    ⟨rfl, trivial⟩ (Reaches.refl _) ⟨⟨0, _, depth c.m0 + 8, s1, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ ?_⟩, trivial⟩
  have wd := fun {o : Nat} {v : Sym} (x : wordX dp conjT wConj.S0 o v = true) ↦ wordX_of H hrs hl1 x
  refine ⟨hl1.2.2.1, hl1.2.2.2, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id (sub r), t1.rbp.trans M.rbp, T.stay t1 fun r hr ↦ ?_, (regX_of hl1.1 s2).trans ((eval_pr env (el 50) (el 70)).2.trans rfl),
    ⟨wd w0, wd w1⟩, ⟨wd w2, wd w3⟩⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [(tmpl_reg hl1 s7).trans T.r13.symm, (tmpl_reg hl1 s6).trans T.r14.symm, (tmpl_reg hl1 s3).trans T.r15.symm, (tmpl_reg hl1 s4).trans T.r12.symm, (tmpl_reg hl1 s5).trans T.rbx.symm]

/-- After `F64::inv`. -/
structure Inverted (c : TCall) (h : Nat) (k w a z : E) (m' : MachineData) : Prop where
  thru : Thru c h k w a z m'
  rax : reg m' .rax = inv64 (mul (F192.ofE z) (conj z)).c0
  s160 : FW c m' 160 (conj z).c0.toNat ∧ FW c m' 168 (conj z).c1.toNat
  s1120 : FW c m' 1120 (conj z).c2.toNat ∧ FW c m' 1128 (0#64 : BitVec 64).toNat

/-- What `F64::inv` asks, at a call from the body. -/
theorem inv_pre (he : Entry c) (H : HomeC c) (hS : invStack + 3840 + 112 ≤ c.S) (hk : KeptC c (depth c.m0 + 8) σ' lines own m) (hrt : RtPre c.rt invStack σ' m) (hr : CallRule m) : InvPre m := by
  have hd := H.depth
  have o8 : 8 ≤ depth c.m0 + 8 := Nat.le_add_left _ _
  have oS : invStack + (depth c.m0 + 8) ≤ c.S := by
    have h1 : depth c.m0 ≤ 3840 + 104 := hd.2.1
    clear hrt hk
    generalize invStack = S at hS ⊢
    omega
  have hf : (ProverAsm.Statement.Commit.X64.frobeniusLabel, ProverAsm.Statement.Commit.X64.frobeniusBytes) ∈ tableRodata := List.mem_append_right tableConsts List.mem_cons_self
  have hs : (".LCPI747_0", reduceNibbles64) ∈ tableRodata := by simp [tableRodata, tableConsts]
  have rin : ∀ {t : Label × List UInt8}, t ∈ tableRodata → (addrOf t.1, t.2.length) ∈ inputs c ++ consts := fun ht ↦
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩))))
  have by1 : ∀ {t : Label × List UInt8}, t ∈ tableRodata → 0 < t.2.length → BytesAt m.dmem (addrOf t.1) t.2 := fun {t} ht h0 i hi ↦
    ((he.ro_seen H hk (rin ht) h0).2 _ (inRange_lt' hi)).trans ((he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ ht).1.1 i hi)
  have l1 := ProverAsm.Contract.Commit.Standard.length_frobeniusBytes
  have l0 : 0 < ProverAsm.Statement.Commit.X64.frobeniusBytes.length := l1 ▸ (by decide : 0 < 6144)
  have b1 := by1 hf l0
  have off1 := fun {t : Label × List UInt8} (ht : t ∈ tableRodata) ↦ he.ro.offStack H hk (f := depth c.m0 + 8) (Sr := invStack) o8 oS (rin ht)
  have o1 := off1 hf
  have o2 := off1 hs
  simp only [l1] at o1
  have ha : (addrOf ".LCPI747_0").toNat % tableAlign ".LCPI747_0" = 0 := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ hs).1.2
  rw [show tableAlign ".LCPI747_0" = 16 by decide +kernel] at ha
  exact ⟨hrt.1, hr.1, ProverAsm.Commit.X64.Standard.frobeniusAt_of_bytes b1, o1.1, Or.symm o1.2, by1 hs (show 0 < reduceNibbles64.length from Nat.succ_pos _), ha, o2.1, Or.symm o2.2⟩

theorem inv_step (he : Entry c) (H : HomeC c) (hinv : Spec (Kraken.label! invSym) InvPre InvPost) (hS : invStack + 3840 + 112 ≤ c.S) {h : Nat} (M : AtInv c kc σ' lines own m h k w a z st) :
    Eventually (step1 Host.exe) (At1 c kc σ' lines own m 3118 (Inverted c h k w a z)) st := by
  have hsp := M.kept.df
  refine pure_step H hinv hS M.kept M.pc (fun h1 h2 ↦ inv_pre he H hS M.kept h1 h2) (Reaches.refl _) (X := fun _ ↦ False) (V := fun _ ↦ False) (kp := own) (L := []) (fun _ h ↦ h) (fun m' hq ↦ ⟨hq.2.2.1, fun q hx ↦ hq.2.1 q fun hy ↦ hx (.inl hy), hq.2.2.2.trans hsp⟩)
    (fun _ hx ↦ hx.elim) fun st1 hq k1 a1 _ ↦ .done _ ?_
  have t1 : Stay c [] own st.data st1.data := .after a1
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(160, 8), (168, 8), (1120, 8), (1128, 8)]) ↦ t1.same (rs := [(160, 8), (168, 8), (1120, 8), (1128, 8)]) (by decide) hr
  exact ⟨a1.pc.trans M.ret, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil, t1.rbp.trans M.rbp,
    M.thru.stay t1 fun r hr ↦ a1.regs r ((by decide : ∀ r ∈ [Reg64.r13, .r14, .r15, .r12, .rbx], calleeSaved r = true) r hr), hq.1.trans (by rw [M.rdi]), ⟨word_same M.s160.1 (q (by decide)), word_same M.s160.2 (q (by decide))⟩,
    ⟨word_same M.s1120.1 (q (by decide)), word_same M.s1120.2 (q (by decide))⟩⟩

theorem back_step (he : Entry c) (H : HomeC c) (hp : Placed tableCode kc) {h : Nat} (M : At1 c kc σ' lines own m 3118 (Inverted c h k w a z) st) :
    Eventually (step1 Host.exe) (At1 c kc σ' lines own m 3145 fun m' ↦ Thru c h k w a z m' ∧ reg m' .rsi = (F192.ofE z⁻¹).c2 ∧ V2 m' .mm6 (F192.ofE z⁻¹).c0 (F192.ofE z⁻¹).c1 ∧
      V2 m' .mm8 (BitVec.ofNat 64 gSpillLo) (BitVec.ofNat 64 gSpillHi)) st := by
  have V := M.val
  obtain ⟨⟨n1, -⟩, ⟨n2, n3⟩, n4⟩ := nib_word he H M.kept
  let vs := vsOf fun i ↦ match i with
    | 20 => addrOf ".LCPI336_5" | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | 53 => (F192.ofE (1 + z)).c0 | 58 => (F192.ofE (k * w)).c2 | 70 => (conj z).c0 | 71 => (conj z).c1 | 72 => (conj z).c2
    | 73 => inv64 (mul (F192.ofE z) (conj z)).c0 | _ => 0
  let env := backT.envAt kc (gh c vs) st.data
  have hrs : backT.regions (gh c vs) = frameReg c.m0 :: [(addrOf ".LCPI336_5", 16)] := rfl
  have ok := back_ok
  simp only [backOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨s1, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩ := ok
  have T := V.thru
  have eI := eval_ba env (el 70) (.var 73)
  rw [show mulBase (elt env (el 70)) ((Sym.var 73).eval env) = F192.ofE z⁻¹ from (inv_eq z).symm] at eI
  refine table_walk_of H M.kept M.rbp hp wBack hrs ⟨n1, trivial⟩ ⟨trivial, trivial⟩ M.pc rfl ⟨T.r15, T.r12, T.rbx, T.r14, T.r13, V.rax, trivial⟩
    ⟨frame_in H hrs (.of V.s160.1 rfl), frame_in H hrs (.of V.s160.2 rfl), frame_in H hrs (.of V.s1120.1 rfl), frame_in H hrs (.of V.s1120.2 rfl), n2, n3, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (fun q hq ↦ ?_)
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, _, depth c.m0, s1, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ ?_⟩, trivial⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact frame_bounds H hrs (bs := [(1120, 16), (160, 16)]) (by decide) q hq
    · rw [List.mem_singleton.mp hq]; exact n4
  have v6 := twoX_of hl1.1 s8
  have b0 : (ba0 (el 70) (.var 73)).eval env = _ := congrArg F192.c0 eI
  have b1 : (ba1 (el 70) (.var 73)).eval env = _ := congrArg F192.c1 eI
  rw [b0, b1] at v6
  refine ⟨hl1.2.2, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil, t1.rbp.trans M.rbp, T.stay t1 fun r hr ↦ ?_,
    (regX_of hl1.1 s9).trans (congrArg F192.c2 eI), v6, twoX_of hl1.1 s10⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  exacts [(tmpl_reg hl1 s7).trans T.r13.symm, (tmpl_reg hl1 s6).trans T.r14.symm, (tmpl_reg hl1 s3).trans T.r15.symm, (tmpl_reg hl1 s4).trans T.r12.symm, (tmpl_reg hl1 s5).trans T.rbx.symm]

/-- **Before the division**: `t` is the dividend, the product `e * p` is in parts. -/
structure Quot (c : TCall) (h : Nat) (k a p s z t : E) (x : Nat → BitVec 64) (m' : MachineData) : Prop where
  r14 : reg m' .r14 = (F192.ofE (1 + z)).c0
  r15 : reg m' .r15 = (F192.ofE z).c0
  r12 : reg m' .r12 = (F192.ofE z).c1
  rbx : reg m' .rbx = (F192.ofE z).c2
  r13 : reg m' .r13 = (F192.ofE t).c2
  rsi : reg m' .rsi = (F192.ofE z⁻¹).c2
  r10 : reg m' .r10 = (F192.ofE a).c2
  mm7 : V2 m' .mm7 (F192.ofE t).c0 (F192.ofE t).c1
  mm6 : V2 m' .mm6 (F192.ofE z⁻¹).c0 (F192.ofE z⁻¹).c1
  mm15 : V2 m' .mm15 (F192.ofE p).c0 (F192.ofE p).c1
  mm14 : V2 m' .mm14 (F192.ofE p).c2 (F192.ofE s).c2
  mm0 : V2 m' .mm0 ((F192.ofE (1 + z)).c0 ^^^ (F192.ofE z).c2) ((F192.ofE z).c1 ^^^ (F192.ofE z).c2)
  mm1 : V2 m' .mm1 (F192.ofE z).c2 ((F192.ofE (1 + z)).c0 ^^^ (F192.ofE z).c1)
  s96 : FW c m' 96 (F192.ofE (1 + z)).c0.toNat ∧ FW c m' 104 (F192.ofE z).c1.toNat
  half : FW c m' 1296 h
  kar : KarAt m'.dmem (tf c.m0 1888) (tf c.m0 2048) (tf c.m0 2080) k
  mm2 : V2 m' .mm2 (x 0) (x 1)
  mm3 : V2 m' .mm3 (x 2) (x 3)
  mm4 : V2 m' .mm4 (x 4) (x 5)
  mm5 : V2 m' .mm5 (x 6) (x 7)
  gen : reg m' .r11 = x 8 ∧ reg m' .rax = x 9 ∧ reg m' .rcx = x 10 ∧ reg m' .rdx = x 11
  sum : x 0 ^^^ x 2 ^^^ (x 4 ^^^ x 6) = (F192.ofE ((1 + z) * p)).c0 ∧ x 1 ^^^ x 3 ^^^ (x 5 ^^^ x 7) = (F192.ofE ((1 + z) * p)).c1 ∧ x 8 ^^^ x 9 ^^^ (x 10 ^^^ x 11) = (F192.ofE ((1 + z) * p)).c2

omit [Host] in
/-- The parts of a product in the registers of a leaf. -/
theorem part_of [Kraken.Labels] {env : Env} {S : SState} {m : MachineData} (hm : Match env S m) (h : partOk S = true) : ∃ x : Nat → BitVec 64, V2 m .mm2 (x 0) (x 1) ∧ V2 m .mm3 (x 2) (x 3) ∧ V2 m .mm4 (x 4) (x 5) ∧ V2 m .mm5 (x 6) (x 7) ∧
    (reg m .r11 = x 8 ∧ reg m .rax = x 9 ∧ reg m .rcx = x 10 ∧ reg m .rdx = x 11) ∧ x 0 ^^^ x 2 ^^^ (x 4 ^^^ x 6) = (pr0 e1 pV).eval env ∧ x 1 ^^^ x 3 ^^^ (x 5 ^^^ x 7) = (pr1 e1 pV).eval env ∧
      x 8 ^^^ x 9 ^^^ (x 10 ^^^ x 11) = (pr2 e1 pV).eval env := by
  unfold partOk at h
  split at h
  · rename_i a b c d x y z w ha hb hc hd hx hy hz hw
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have two : ∀ {r : RegMm} {l : List Sym}, l ∈ [a, b, c, d] → S.vreg r = some l → V2 m r ((vlaneAt l 0).eval env) ((vlaneAt l 1).eval env) := fun {r l} hl hr j hj ↦ by
      rw [hm.vregs r l hr j hj]
      match j, hj with
      | 0, _ => rfl
      | 1, _ => rfl
      | j + 2, hj =>
        have h5 := (h1 (j + 2) (by omega)).resolve_left (by omega) l hl
        split at h5
        · rename_i e; rw [e]; rfl
        · cases h5
    have g0 := xeq_eval (env := env) _ _ _ h2
    have g1 := xeq_eval (env := env) _ _ _ h3
    have g2 := xeq_eval (env := env) _ _ _ h4
    rw [eval_xr, eval_xr, eval_xr] at g0 g1 g2
    refine ⟨fun i ↦ [(vlaneAt a 0).eval env, (vlaneAt a 1).eval env, (vlaneAt b 0).eval env, (vlaneAt b 1).eval env, (vlaneAt c 0).eval env, (vlaneAt c 1).eval env, (vlaneAt d 0).eval env, (vlaneAt d 1).eval env,
      x.eval env, y.eval env, z.eval env, w.eval env].getD i 0, two (by simp) ha, two (by simp) hb, two (by simp) hc, two (by simp) hd, ⟨hm.regs _ _ hx, hm.regs _ _ hy, hm.regs _ _ hz, hm.regs _ _ hw⟩, g0, g1, g2⟩
  · cases h

theorem prod_step (H : HomeC c) (hp : Placed tableCode kc) {h : Nat} (M : At1 c kc σ' lines own m 3145 (fun m' ↦ Thru c h k w a z m' ∧ reg m' .rsi = (F192.ofE z⁻¹).c2 ∧ V2 m' .mm6 (F192.ofE z⁻¹).c0 (F192.ofE z⁻¹).c1 ∧
      V2 m' .mm8 (BitVec.ofNat 64 gSpillLo) (BitVec.ofNat 64 gSpillHi)) st) (hin : CoefIn c k w a p s st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ x, At1 c kc σ' lines own m 3194 (Quot c h k a p s z (a + k * w + (1 + z) * p) x) st' ∧ Stay c [(96, 112)] own st.data st'.data) st := by
  obtain ⟨T, hsi, h6, h8⟩ := M.val
  obtain ⟨o0, o1, o2⟩ := one_add z
  let vs := vsOf fun i ↦ match i with
    | 48 => (F192.ofE a).c2 | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | 53 => (F192.ofE (1 + z)).c0 | 56 => (F192.ofE (a + k * w)).c0 | 57 => (F192.ofE (a + k * w)).c1 | 58 => (F192.ofE (k * w)).c2
    | 60 => (F192.ofE p).c0 | 61 => (F192.ofE p).c1 | 62 => (F192.ofE p).c2 | 66 => (F192.ofE s).c2 | 74 => (F192.ofE z⁻¹).c0 | 75 => (F192.ofE z⁻¹).c1 | 76 => (F192.ofE z⁻¹).c2 | _ => 0
  let env := prodT.envAt kc (gh c vs) st.data
  have hrs : prodT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have ok := prod_ok
  simp only [prodOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, w0⟩, w1⟩, s13⟩, s14⟩ := ok
  have ee : elt env e1 = F192.ofE (1 + z) := by
    show (⟨(F192.ofE (1 + z)).c0, (F192.ofE z).c1, (F192.ofE z).c2⟩ : F192) = ⟨(F192.ofE (1 + z)).c0, (F192.ofE (1 + z)).c1, (F192.ofE (1 + z)).c2⟩
    rw [o1, o2]
  have ep : elt env (mulE e1 pV) = F192.ofE ((1 + z) * p) := elt_mul ee rfl
  have p0 : (pr0 e1 pV).eval env = (F192.ofE ((1 + z) * p)).c0 := congrArg F192.c0 ep
  have p1 : (pr1 e1 pV).eval env = (F192.ofE ((1 + z) * p)).c1 := congrArg F192.c1 ep
  have p2 : (pr2 e1 pV).eval env = (F192.ofE ((1 + z) * p)).c2 := congrArg F192.c2 ep
  have vec : ∀ q ∈ prodT.vregs, VecOk env q.2 (st.data.zmms.get512 q.1) := fun q hq ↦ mem_of_allOf (P := fun p : RegMm × List Sym ↦ VecOk env p.2 (st.data.zmms.get512 p.1)) (l := prodT.vregs)
    ⟨h6.vecOk rfl rfl, h8.vecOk rfl rfl, trivial⟩ hq
  have sub : ∀ r ∈ [(96, 112)], r ∈ coefL := by decide
  have x1 : (F192.ofE (1 + z)).c0 ^^^ (F192.ofE z).c1 = (xr (.var 53) (.var 51)).eval env := (eval_xr env (.var 53) (.var 51)).symm
  refine table_walk H M.kept M.rbp hp wProd hrs trivial trivial M.pc rfl ⟨T.r15, T.r12, T.rbx, T.r14, T.r13, hsi, trivial⟩
    ⟨frame_in H hrs (.of T.acc.1 rfl), frame_in H hrs (.of (word8.mp T.acc.2) rfl), frame_in H hrs (.of T.s224.1 rfl), frame_in H hrs (.of T.s224.2 (congrArg BitVec.toNat x1.symm)), frame_in H hrs (.of T.s96.1 rfl), frame_in H hrs (.of T.s96.2 rfl),
      frame_in H hrs (.of T.s352.1 rfl), frame_in H hrs (.of T.s352.2 rfl), frame_in H hrs (.of hin.p.1.1 rfl), frame_in H hrs (.of (word8.mp hin.p.1.2) rfl), frame_in H hrs (.of hin.p.2 rfl), frame_in H hrs (.of hin.s.2 rfl),
      frame_in H hrs (.of hin.a.2 rfl), trivial⟩ trivial trivial vec (bs := [(96, 16), (384, 16), (480, 16), (224, 16), (32, 16), (352, 16)]) rfl (by decide)
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, _, depth c.m0, s1, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ ?_⟩, trivial⟩
  have wd := fun {o : Nat} {v : Sym} (x : wordX dp prodT wProd.S0 o v = true) ↦ wordX_of H hrs hl1 x
  obtain ⟨x, y1, y2, y3, y4, y5, y6, y7, y8⟩ := part_of hl1.1 part_ok
  obtain ⟨a0, a1, a2⟩ := limbs_add (a + k * w) ((1 + z) * p)
  obtain ⟨-, -, b2⟩ := limbs_add a (k * w)
  have v0 := twoX_of hl1.1 s11
  have v1 := twoX_of hl1.1 s12
  have v7 := twoX_of hl1.1 s13
  have g13 := regX_of hl1.1 s14
  rw [eval_xr, eval_xr] at v0
  rw [eval_xr] at v1
  rw [eval_xr, eval_xr, p0, p1] at v7
  rw [eval_xr, eval_xr, p2] at g13
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) ↦ t1.same (rs := [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) (by decide) hr
  refine ⟨x, ⟨hl1.2.2, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id (sub r), t1.rbp.trans M.rbp,
    ⟨tmpl_reg hl1 s5, tmpl_reg hl1 s2, tmpl_reg hl1 s3, tmpl_reg hl1 s4, ?_, tmpl_reg hl1 s6, tmpl_reg hl1 s7, ?_, twoX_of hl1.1 s8, twoX_of hl1.1 s9, twoX_of hl1.1 s10, v0, v1, ⟨wd w0, wd w1⟩,
      word_same T.half (q (by decide)), kar_keep T.kar (q (by decide)) (q (by decide)) (q (by decide)), y1, y2, y3, y4, y5, y6.trans p0, y7.trans p1, y8.trans p2⟩⟩, t1⟩
  · rw [a2, b2, BitVec.xor_comm (F192.ofE a).c2]; exact g13
  · rw [a0, a1]; exact v7

theorem quot_step (he : Entry c) (H : HomeC c) (hp : Placed tableCode kc) {h : Nat} (hz : z ≠ 0) {x : Nat → BitVec 64} (M : At1 c kc σ' lines own m 3194 (Quot c h k a p s z (a + k * w + (1 + z) * p) x) st) (hin : CoefIn c k w a p s st.data) :
    Eventually (step1 Host.exe) (CoefOut c kc σ' lines own h k w a p s z m) st := by
  have V := M.val
  obtain ⟨⟨n1, -⟩, ⟨n2, n3⟩, n4⟩ := nib_word he H M.kept
  obtain ⟨o0, o1, o2⟩ := one_add z
  let t := a + k * w + (1 + z) * p
  let vs := vsOf fun i ↦ match i with
    | 19 => reg c.m0 .r8 | 20 => addrOf ".LCPI336_5" | 46 => (F192.ofE a).c0 | 47 => (F192.ofE a).c1 | 48 => (F192.ofE a).c2 | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | 53 => (F192.ofE (1 + z)).c0
    | 60 => (F192.ofE p).c0 | 61 => (F192.ofE p).c1 | 62 => (F192.ofE p).c2 | 64 => (F192.ofE s).c0 | 65 => (F192.ofE s).c1 | 66 => (F192.ofE s).c2 | 74 => (F192.ofE z⁻¹).c0 | 75 => (F192.ofE z⁻¹).c1 | 76 => (F192.ofE z⁻¹).c2
    | 77 => (F192.ofE t).c0 | 78 => (F192.ofE t).c1 | 79 => (F192.ofE t).c2 | 80 => x 0 | 81 => x 1 | 82 => x 2 | 83 => x 3 | 84 => x 4 | 85 => x 5 | 86 => x 6 | 87 => x 7 | 88 => x 8 | 89 => x 9 | 90 => x 10 | 91 => x 11 | _ => 0
  let env := quotT.envAt kc (gh c vs) st.data
  have hrs : quotT.regions (gh c vs) = frameReg c.m0 :: [(addrOf ".LCPI336_5", 16)] := rfl
  have ok := quot_ok
  simp only [quotOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩ := ok
  have ep : elt env (el 60) = F192.ofE p := rfl
  have es : elt env (el 64) = F192.ofE s := rfl
  have ea : elt env (el 46) = F192.ofE a := rfl
  have ee : elt env e1 = F192.ofE (1 + z) := by
    show (⟨(F192.ofE (1 + z)).c0, (F192.ofE z).c1, (F192.ofE z).c2⟩ : F192) = ⟨(F192.ofE (1 + z)).c0, (F192.ofE (1 + z)).c1, (F192.ofE (1 + z)).c2⟩
    rw [o1, o2]
  have eb : elt env (mulE (el 77) (el 74)) = F192.ofE (t * z⁻¹) := elt_mul rfl rfl
  have ex : elt env pe = F192.ofE ((1 + z) * p) := by
    show (⟨(pe 0).eval env, (pe 1).eval env, (pe 2).eval env⟩ : F192) = ⟨(F192.ofE ((1 + z) * p)).c0, (F192.ofE ((1 + z) * p)).c1, (F192.ofE ((1 + z) * p)).c2⟩
    rw [← V.sum.1, ← V.sum.2.1, ← V.sum.2.2]
    show (⟨(xr (xr (.var 80) (.var 82)) (xr (.var 84) (.var 86))).eval env, (xr (xr (.var 81) (.var 83)) (xr (.var 85) (.var 87))).eval env, (xr (xr (.var 88) (.var 89)) (xr (.var 90) (.var 91))).eval env⟩ : F192) = _
    simp only [eval_xr]
    rfl
  have en : ends z (a + k * w) p = (p, t * z⁻¹) := ite_eq_right hz
  have em : elt env (hs e1 pV (mulE (el 77) (el 74))) = F192.ofE (mid z (a + k * w) p s) := by
    unfold mid
    rw [en]
    exact elt_add (elt_mul ee es) (elt_add ep eb)
  have vec : ∀ q ∈ quotT.vregs, VecOk env q.2 (st.data.zmms.get512 q.1) := fun q hq ↦ mem_of_allOf (P := fun p : RegMm × List Sym ↦ VecOk env p.2 (st.data.zmms.get512 p.1)) (l := quotT.vregs)
    ⟨V.mm7.vecOk rfl rfl, V.mm6.vecOk rfl rfl, V.mm2.vecOk rfl rfl, V.mm3.vecOk rfl rfl, V.mm4.vecOk rfl rfl, V.mm5.vecOk rfl rfl, V.mm15.vecOk rfl rfl, V.mm14.vecOk rfl rfl, V.mm0.vecOk (eval_xr _ _ _) (eval_xr _ _ _), V.mm1.vecOk rfl (eval_xr _ _ _), trivial⟩ hq
  have sub : ∀ r ∈ sentL, r ∈ coefL := by decide
  refine table_walk_of H M.kept M.rbp hp wQuot hrs ⟨n1, trivial⟩ ⟨trivial, trivial⟩ M.pc rfl ⟨V.r15, V.r12, V.rbx, V.r14, V.r13, V.rsi, V.gen.1, V.gen.2.1, V.gen.2.2.1, V.gen.2.2.2, V.r10, trivial⟩
    ⟨frame_in H hrs (.of V.s96.1 rfl), frame_in H hrs (.of V.s96.2 rfl), n2, n3, polyW_in H hrs hin ⟨rfl, ea, ep, es⟩⟩ ⟨rfl, trivial⟩ trivial vec (fun q hq ↦ ?_)
    ⟨rfl, trivial⟩ (Reaches.refl _) ⟨⟨0, sentL, depth c.m0 + 8, s1, by omega, fun st1 hl1 _ k1 t1 ↦ .done _ ?_⟩, trivial⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact frame_bounds H hrs (bs := [(96, 16), (32, 16)] ++ polyB) (by decide) q hq
    · rw [List.mem_singleton.mp hq]; exact n4
  obtain ⟨⟨r1, r2⟩, h0, h1, h2, h3, g0, g2, g3⟩ := sent_out (s := s) H hrs hl1 s6 ex (elt_add ea em) (elt_add es em) es
  have q := fun {o n : Nat} (hr : (o, n) ∈ [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) ↦ t1.same (rs := [(1296, 8), (1888, 16), (2048, 16), (2080, 16)]) (by decide) hr
  refine ⟨hl1.2.2.1, hl1.2.2.2, k1, (M.stay.trans t1 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id (sub r), r1, r2, tmpl_reg hl1 s5, ⟨tmpl_reg hl1 s2, tmpl_reg hl1 s3, tmpl_reg hl1 s4⟩, word_same V.half (q (by decide)),
    kar_keep V.kar (q (by decide)) (q (by decide)) (q (by decide)), ?_, h1, h2, h3, ?_, g2, g3⟩
  all_goals rw [en]
  exacts [h0, g0]

/-- **The coefficients of the round's polynomial**, from the halved weights to the call that sends the first. -/
public theorem coef (he : Entry c) (H : HomeC c) (hp : Placed tableCode kc) (hinv : Spec (Kraken.label! invSym) InvPre InvPost) (hS : invStack + 3840 + 112 ≤ c.S) (hpc : st.pc = Host.addrOf (kc + 2963)) (hk : KeptC c (depth c.m0) σ' lines own st.data)
    (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (h15 : reg st.data .r15 = (F192.ofE k).c2) {h : Nat} (hax : reg st.data .rax = BitVec.ofNat 64 h) (hh : h < 2 ^ 64) {zp : BitVec 64} (h11 : reg st.data .r11 = zp) {v L : Nat} (hv : FW c st.data 1920 v)
    (hL : FW c st.data 672 L) (hlt : v < L) (hin : CoefIn c k w a p s st.data) {r : BitVec 64 × Nat} (hr : r ∈ inputs c ++ consts) {o : Nat} (ho : o + 24 ≤ r.2) (hzp : zp = off r.1 o) (hze : EAt st.data.dmem zp z) :
    Eventually (step1 Host.exe) (CoefOut c kc σ' lines own h k w a p s z st.data) st := by
  refine (mix_step he H hp hpc hk hbp h15 hax hh h11 hv hL hlt hin hr ho hzp hze).bind fun st1 h1 ↦ ?_
  rcases h1 with ⟨hz, M⟩ | ⟨hz, M⟩
  · exact zero_step H hp hz M (hin.stay M.stay)
  · exact (norm_step H hp M).bind fun st2 M2 ↦ (conj_step H hp M2).bind fun st3 M3 ↦ (inv_step he H hinv hS M3).bind fun st4 M4 ↦ (back_step he H hp M4).bind fun st5 M5 ↦ (prod_step H hp M5 (hin.stay M5.stay)).bind fun st6 ⟨x, M6, t6⟩ ↦
      quot_step he H hp hz M6 ((hin.stay M5.stay).stay t6)

end

#guard_axioms coef

end ProverAsm.Bus.X64.Table.Prove.Mix
