module

public import ProverAsm.Bus.X64.Balance.Share.Kit
import all ProverAsm.Bus.X64.Balance.Share.Walks
import ProverAsm.Heavy

/-!
# The sums over the pairs of a round of the bytecode's share (directives 5576 to 5835)

Three loops over the `n` pairs: `c0` at 5589, `c2` at 5646, and at 5713 the coefficient that the verifier computes itself and the code does not send. `sums_step`: from a round's head (`AtRound`) to the two scalars in the frame
(`AtSums`).
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Bus.X64.Balance.Share
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk net_red)
open ProverAsm.Bus.X64.Products.FoldWord (foldOk foldOk_eval lwk_add)
open ProverAsm.Field.Lanes (tab0 tab1)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-! ## The values -/

/-- The limbs that the ghosts from `g` on name. -/
def gv (g m : Nat) : Sym := .var (g + m)

/-- The limbs of the sum of two elements, at the ghosts from `g` and from `g + 3` on. -/
def gx (g m : Nat) : Sym := .bin .xor .W64 (.var (g + m)) (.var (g + 3 + m))

/-- Register `r` is ghost `lv` XOR limb `k` of the product of `Y` and `D`. -/
def limbOk (S : SState) (r : Reg64) (lv k : Nat) (Y D : Nat → Sym) : Bool := match S.reg r with
  | some w => foldOk w lv k Y D
  | none => false

/-- The lanes of the vector register `r` are the ghosts `lv` and `lv + 1` XOR the first two limbs of the product. -/
def lanesOk (S : SState) (r : RegMm) (lv : Nat) (Y D : Nat → Sym) : Bool := match S.vreg r with
  | some [x, y] => foldOk x lv 0 Y D && foldOk y (lv + 1) 1 Y D
  | _ => false

/-- Register `r` is the smaller of `x` and `y`. -/
def minOk (S : SState) (r : Reg64) (x y : Sym) : Bool := match S.reg r with
  | some (.ite _ a b) => a == x && b == y
  | _ => false

/-- The term of pair `u` in a round's constant coefficient, and in its second. -/
def term0 (ws ss : Array E) (u : Nat) : E := ws.getD (2 * u) 0 * ss.getD (2 * u) 0
def term2 (ws ss : Array E) (u : Nat) : E := (ws.getD (2 * u) 0 + ws.getD (2 * u + 1) 0) * (ss.getD (2 * u) 0 + ss.getD (2 * u + 1) 0)

/-- **A round of the share in its tables**: what every cut of the round has before the tables are folded. R15 and RBX are the tables. -/
structure Tabs [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (r : Nat) (wb sb : BitVec 64) (ws ss : Array E) (n : Nat) (m : MachineData) : Prop where
  ctx : Ctx c F z Fs Cs pv s sp bytes σ' lines [(wb, 24 * ws.size), (sb, 24 * ss.size)] m
  weights : EsAt m.dmem wb ws.toList
  slots : EsAt m.dmem sb ss.toList
  r15 : reg m .r15 = wb
  rbx : reg m .rbx = sb
  capW : FW c m 208 ws.size
  capS : FW c m 16 ss.size
  round : FW c m 64 r
  halfW : FW c m 32 n
  halfS : FW c m 56 n

/-- **Before the first `add_scalar`** (directive 5835): the two coefficients that are sent, at `272` and `320`. -/
structure AtSums [Kraken.Labels] (c : Call) (F : Fix) (z : BitVec 64 × Nat) (Fs : Nat → FormBufs) (Cs : ClaimBufs) (pv : VecHdr) (s : BusState) (sp : Sponge) (bytes : List UInt8) (σ' : RtState) (lines : Nat → BitVec 64 × Nat)
    (r : Nat) (wb sb : BitVec 64) (ws ss : Array E) (n : Nat) (m : MachineData) : Prop where
  tabs : Tabs c F z Fs Cs pv s sp bytes σ' lines r wb sb ws ss n m
  c0 : BytesAt m.dmem (bf c.m0 272) (sumTo n (term0 ws ss)).toBytes
  c2 : BytesAt m.dmem (bf c.m0 320) (sumTo n (term2 ws ss)).toBytes

/-- The ghosts of a loop over the pairs, at pair `j`: the sums `a` of the first loop and `b` of the second, and the third's words. -/
def pairG [Kraken.Labels] (wb sb : BitVec 64) (ws ss : Array E) (o n j : Nat) (a b : E) (x y w : BitVec 64) : List (BitVec 64) :=
  [nibAddr, wb + BitVec.ofNat 64 (48 * j), sb + BitVec.ofNat 64 (48 * j), wb, sb, BitVec.ofNat 64 n, BitVec.ofNat 64 (o + 48 * j), BitVec.ofNat 64 (n - j), lwk 0 a, lwk 1 a, lwk 2 a, 0,
    lwk 0 (ws.getD (2 * j) 0), lwk 1 (ws.getD (2 * j) 0), lwk 2 (ws.getD (2 * j) 0), lwk 0 (ws.getD (2 * j + 1) 0), lwk 1 (ws.getD (2 * j + 1) 0), lwk 2 (ws.getD (2 * j + 1) 0),
    lwk 0 (ss.getD (2 * j) 0), lwk 1 (ss.getD (2 * j) 0), lwk 2 (ss.getD (2 * j) 0), lwk 0 (ss.getD (2 * j + 1) 0), lwk 1 (ss.getD (2 * j + 1) 0), lwk 2 (ss.getD (2 * j + 1) 0),
    lwk 0 b, lwk 1 b, lwk 2 b, x, y, w]

end

public section

theorem minOk_reg {S : SState} {r : Reg64} {x y : Sym} (h : minOk S r x y = true) : ∃ b, S.reg r = some (.ite b x y) := by
  unfold minOk at h
  split at h
  · rename_i b a a' hr
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
    exact ⟨b, by rw [hr, h.1, h.2]⟩
  · cases h

theorem sumTo_zero (f : Nat → E) : sumTo 0 f = 0 := rfl

theorem sumTo_succ (n : Nat) (f : Nat → E) : sumTo (n + 1) f = sumTo n f + f n := by
  unfold sumTo
  rw [List.range_succ, List.foldl_append]
  rfl

theorem add64 (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by simp [BinOp.apply, low, ext]
theorem sub64 (x y : BitVec 64) : BinOp.apply .sub .W64 x y = x - y := by simp [BinOp.apply, low, ext]
theorem xor64 (x y : BitVec 64) : BinOp.apply .xor .W64 x y = x ^^^ y := by simp [BinOp.apply, low, ext]

theorem and_self64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by simp [BinOp.apply, low, ext]

theorem step_sub {n j : Nat} (hj : j < n) : BinOp.apply .sub .W64 (BitVec.ofNat 64 (n - j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n - (j + 1)) := by
  rw [sub64, show n - j = n - (j + 1) + 1 by omega, BitVec.ofNat_add, BitVec.add_sub_cancel]

theorem step_add (o a j : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 (o + a * j)) = BitVec.ofNat 64 (o + a * (j + 1)) := by
  rw [add64, ← BitVec.ofNat_add]
  congr 1
  rw [Nat.mul_add]
  omega

/-- A loop's last test: it ends when no pair is left. -/
theorem left_zero [Kraken.Labels] {env : Env} {x : Sym} {n j : Nat} {b : Bool} (hn : n < 2 ^ 64) (hj : j < n) (hx : x.eval env = BitVec.ofNat 64 (n - j)) (h : (SBool.not (.cmp .eq .W64 (.bin .sub .W64 x (.lit 1)) (.lit 0))).eval env = b) :
    b = false ↔ j + 1 = n := by
  simp only [SBool.eval, Sym.eval, hx, step_sub hj] at h
  have h1 := BackWalks.eq_zero (x := BitVec.ofNat 64 (n - (j + 1))) rfl
  rw [h1, BackWalks.ofNat_lt (by omega)] at h
  rw [← h, Bool.not_eq_false', decide_eq_true_iff]
  omega

section
variable {k : Nat} {st' : MachineState} {lv i : Nat} {Y D : Nat → Sym} {y d a : E} {r : Reg64} {v : RegMm}

theorem gv_eval [Kraken.Labels] {env : Env} {g : Nat} {x : E} (h : ∀ m < 3, env.vars (g + m) = lwk m x) : ∀ m < 3, (gv g m).eval env = lwk m x := h

theorem gx_eval [Kraken.Labels] {env : Env} {g : Nat} {x y : E} (h : ∀ m < 3, env.vars (g + m) = lwk m x) (h' : ∀ m < 3, env.vars (g + 3 + m) = lwk m y) : ∀ m < 3, (gx g m).eval env = lwk m (x + y) := fun m hm ↦ by
  show BinOp.apply .xor .W64 (env.vars _) (env.vars _) = _
  rw [h m hm, h' m hm, xor64, lwk_add hm]

/-- **A register that gets a limb of a product.** -/
theorem limbOk_eval [Host] {lf : Leaf} {env : Env} (hl : lf.Holds env k st') (h : limbOk lf.S r lv i Y D = true) (hi : i < 3) (hY : ∀ m < 3, (Y m).eval env = lwk m y) (hD : ∀ m < 3, (D m).eval env = lwk m d) (ha : env.vars lv = lwk i a) :
    reg st'.data r = lwk i (a + y * d) := by
  unfold limbOk at h
  split at h
  · rename_i w hw
    rw [show reg st'.data r = _ from hl.1.regs r w hw, foldOk_eval h, net_red hi hY hD, ha, lwk_add hi]
  · cases h

/-- **A vector register that gets the first two limbs of a product.** -/
theorem lanesOk_eval [Host] {lf : Leaf} {env : Env} (hl : lf.Holds env k st') (h : lanesOk lf.S v lv Y D = true) (hY : ∀ m < 3, (Y m).eval env = lwk m y) (hD : ∀ m < 3, (D m).eval env = lwk m d) (h0 : env.vars lv = lwk 0 a)
    (h1 : env.vars (lv + 1) = lwk 1 a) : X2 st'.data v (lwk 0 (a + y * d)) (lwk 1 (a + y * d)) := by
  unfold lanesOk at h
  split at h
  · rename_i p q hw
    rw [Bool.and_eq_true] at h
    exact .of (hl.1.vregs v _ hw) (by rw [foldOk_eval h.1, net_red (by decide) hY hD, h0, lwk_add (by decide)]) (by rw [foldOk_eval h.2, net_red (by decide) hY hD, h1, lwk_add (by decide)])
  · cases h

end

section
variable [Host] {k : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {st st' : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge} {bytes : List UInt8}
  {r n j : Nat} {wb sb : BitVec 64} {ws ss : Array E} {m m' : MachineData} {L : List (Nat × Nat)}

set_option quotPrecheck false in
local notation "Tabs'" => Tabs c F z Fs Cs pv s sp bytes σ' lines r wb sb ws ss n

/-- The two tables are two blocks. -/
theorem Tabs.ne (h : Tabs' m) : (wb, 24 * ws.size) ≠ (sb, 24 * ss.size) := by
  have hn := own_nodup h.ctx.body.call
  rw [List.nodup_append, List.nodup_append] at hn
  have := hn.2.1.2.1
  simp only [List.nodup_cons, List.mem_singleton] at this
  exact this.1

omit [Host] in
/-- Two regions with no common byte. -/
theorem seen_apart {S0 : Nat} {m0 : MachineData} {n0 : Nat} {d : DataMem} {a b : BitVec 64 × Nat} (ha : Seen S0 m0 n0 d a) (hb : Seen S0 m0 n0 d b) (h : ∀ q, InRange a.1 a.2 q → ¬ InRange b.1 b.2 q) : Apart a.1 a.2 b.1 b.2 :=
  Fragment.apart_of_disjoint ha.pos hb.pos ha.noWrap hb.noWrap h

omit [Host] in
/-- A part's byte is one of the whole. -/
theorem part_in {b : BitVec 64} {N o w : Nat} (hw : NoWrap b N) (ho : o + w ≤ N) {q : BitVec 64} (hq : InRange (b + BitVec.ofNat 64 o) w q) : InRange b N q := by
  unfold NoWrap at hw
  by_cases h0 : w = 0
  · subst h0
    exact absurd hq (Nat.not_lt_zero _)
  have hb : (b + BitVec.ofNat 64 o).toNat = b.toNat + o := toNat_add_ofNat _ _ (by omega)
  have := (inRange_iff (by omega)).mp hq
  exact (inRange_iff hw).mpr (by omega)

/-- **The regions of a loop over two tables**: the nibble table, and `w` bytes of each table. -/
theorem table_regions (hE : AtEntry c) {own : List (BitVec 64 × Nat)} (hb : Body c σ' lines own 0 m) {x y : BitVec 64 × Nat} (hx : x ∈ own) (hy : y ∈ own) (hne : x ≠ y) {o o' w : Nat} (h0 : 0 < w) (ho : o + w ≤ x.2) (ho' : o' + w ≤ y.2) :
    AllOf (Seen c.S c.m0 64 m.dmem) [(nibAddr, 16), (x.1 + BitVec.ofNat 64 o, w), (y.1 + BitVec.ofNat 64 o', w)] ∧
      ([(nibAddr, 16), (x.1 + BitVec.ofNat 64 o, w), (y.1 + BitVec.ofNat 64 o', w)] : List (BitVec 64 × Nat)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  obtain ⟨t1, -, -, -, t5⟩ := hE.nibbles hb
  have hk := hb.call
  obtain ⟨-, x2, -, -, x5, -⟩ := own_live hk hx
  obtain ⟨-, y2, -, -, y5, -⟩ := own_live hk hy
  have s1 : Seen c.S c.m0 64 m.dmem (x.1 + BitVec.ofNat 64 o, w) := (own_seen hE.home hE.args hk hx le_rfl x5).part ho h0
  have s2 : Seen c.S c.m0 64 m.dmem (y.1 + BitVec.ofNat 64 o', w) := (own_seen hE.home hE.args hk hy le_rfl y5).part ho' h0
  refine ⟨⟨t1, s1, s2, trivial⟩, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact seen_apart t1 s1 fun q hq hq' ↦ t5 x hx q hq (part_in x2 ho hq')
    · exact seen_apart t1 s2 fun q hq hq' ↦ t5 y hy q hq (part_in y2 ho' hq')
  · rw [List.mem_singleton.mp hr]
    exact seen_apart s1 s2 fun q hq hq' ↦ hne (own_eq hk hx hy (part_in x2 ho hq) (part_in y2 ho' hq'))

set_option quotPrecheck false in
local notation "env'" T ", " vs => (T).envAt k (ghosts c.m0 2456 vs) st.data

/-- **A turn of a loop over the pairs**, which writes no memory. -/
theorem Tabs.go (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : Tabs' st.data) (hn : ws.size = 2 * n ∧ ss.size = 2 * n) (hj : j < n) {i : Nat} {o : Int} {o' : Nat} (ho : o = (o' : Int)) {regs : List (Reg64 × Sym)}
    {vregs : List (RegMm × List Sym)} {lv : List Leaf} (hw : run balanceCode Share.jt Share.cuts (pairT i o regs vregs).i (pairT i o regs vregs).S = some lv) (hpc : st.pc = Host.addrOf (k + i)) {a b : E} {x y w : BitVec 64}
    (hregs : AllOf (fun p ↦ reg st.data p.1 = p.2.eval (env' (pairT i o regs vregs), (pairG wb sb ws ss o' n j a b x y w))) regs)
    (hvr : AllOf (fun p ↦ VecOk (env' (pairT i o regs vregs), (pairG wb sb ws ss o' n j a b x y w)) p.2 (st.data.zmms.get512 p.1)) vregs)
    (hlv : (lv.all fun lf ↦ writesWithin lf.S [] && lf.S.reg .rsp == some (.ptr 0 ((8 : Nat) : Int)) && lf.S.reg .r15 == some (.var 21) && lf.S.reg .rbx == some (.var 22)) = true)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (env' (pairT i o regs vregs), (pairG wb sb ws ss o' n j a b x y w)) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (env' (pairT i o regs vregs), (pairG wb sb ws ss o' n j a b x y w)) k st' → Tabs' st'.data → Eventually (step1 Host.exe) R st') lv) : Eventually (step1 Host.exe) R st := by
  have hX : ∀ b ∈ [(wb, 24 * ws.size), (sb, 24 * ss.size)], b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ [(wb, 24 * ws.size), (sb, 24 * ss.size)]) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  obtain ⟨hr, hpw⟩ := table_regions hE h.ctx.body (hX _ List.mem_cons_self) (hX _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))) h.ne (o := 48 * j) (o' := 48 * j) (w := 48) (by decide) (by show _ ≤ 24 * ws.size; omega)
    (by show _ ≤ 24 * ss.size; omega)
  obtain ⟨-, t2, t3, t4, -⟩ := hE.nibbles h.ctx.body
  have hrs : (pairT i o regs vregs).regions (ghosts c.m0 2456 (pairG wb sb ws ss o' n j a b x y w)) = frameReg c.m0 2456 64 :: [(nibAddr, 16), (wb + BitVec.ofNat 64 (48 * j), 48), (sb + BitVec.ofNat 64 (48 * j), 48)] := rfl
  have al : ∀ b : BitVec 64, BinOp.apply .add .W64 b (BitVec.ofNat 64 (o' + 48 * j)) = b + BitVec.ofNat 64 (48 * j) + BitVec.ofInt 64 o := fun b ↦ by
    rw [add64, ho, BitVec.ofInt_natCast, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm o']
  have wd : ∀ e < 2, ∀ l < 3, WordAt st.data.dmem (wb + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (24 * e + 8 * l)) 8 (lwk l (ws.getD (2 * j + e) 0)).toNat := fun e he l hl ↦ by
    have := es_word h.weights (i := 2 * j + e) (by omega) hl
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 48 * j + (24 * e + 8 * l) = 24 * (2 * j + e) + 8 * l by omega]
  have sd : ∀ e < 2, ∀ l < 3, WordAt st.data.dmem (sb + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 (24 * e + 8 * l)) 8 (lwk l (ss.getD (2 * j + e) 0)).toNat := fun e he l hl ↦ by
    have := es_word h.slots (i := 2 * j + e) (by omega) hl
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, show 48 * j + (24 * e + 8 * l) = 24 * (2 * j + e) + 8 * l by omega]
  refine h.ctx.body.go hE hS hp hw hrs hr hpw hpc ⟨h.ctx.body.call.rsp.trans (body_rsp 2456), h.r15, h.rbx, hregs⟩
    ⟨⟨rfl, ?_⟩, ⟨rfl, t3⟩, ⟨rfl, wd 0 (by decide) 0 (by decide)⟩, ⟨rfl, wd 0 (by decide) 1 (by decide)⟩, ⟨rfl, wd 0 (by decide) 2 (by decide)⟩, ⟨rfl, wd 1 (by decide) 0 (by decide)⟩, ⟨rfl, wd 1 (by decide) 1 (by decide)⟩,
      ⟨rfl, wd 1 (by decide) 2 (by decide)⟩, ⟨rfl, sd 0 (by decide) 0 (by decide)⟩, ⟨rfl, sd 0 (by decide) 1 (by decide)⟩, ⟨rfl, sd 0 (by decide) 2 (by decide)⟩, ⟨rfl, sd 1 (by decide) 0 (by decide)⟩, ⟨rfl, sd 1 (by decide) 1 (by decide)⟩,
      ⟨rfl, sd 1 (by decide) 2 (by decide)⟩, trivial⟩
    ⟨al wb, al sb, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ hvr hret (allOf_of_forall fun lf hlf st' hl _ ↦ mem_of_allOf cont hlf st' hl ?_)
  · show WordAt _ (nibAddr + BitVec.ofNat 64 0) 8 _
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact t2
  · show (BinOp.apply .and .W64 (nibAddr + BitVec.ofInt 64 0) (BitVec.ofNat 64 15)).toNat < 1
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact aligned t4
  · have h1 := List.all_eq_true.mp hlv lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ := h1
    obtain ⟨g1, g2⟩ := h.ctx.walk (wb := []) (bs := [(wb, 24 * ws.size), (sb, 24 * ss.size)]) hE hS hrs hr hpw hl w1 w0 (fun p hp ↦ by cases hp) (fun b hb ↦ by cases hb) (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
    have e1 : Eqs st.data.dmem st'.data.dmem wb (24 * ws.toList.length) := Eqs.ofOwn g2.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_cons_self, rfl, le_rfl⟩)
    have e2 : Eqs st.data.dmem st'.data.dmem sb (24 * ss.toList.length) := Eqs.ofOwn g2.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, le_rfl⟩)
    exact ⟨g1, e1.es h.weights, e2.es h.slots, tmpl_reg (st := st) hl w2, tmpl_reg (st := st) hl w3, g2.fw h.capW (by decide) (by omega), g2.fw h.capS (by decide) (by omega), g2.fw h.round (by decide) (by omega),
      g2.fw h.halfW (by decide) (by omega), g2.fw h.halfS (by decide) (by omega)⟩

/-! ## The three loops -/

/-- **The third loop** (directives 5713 to 5827), from pair `j`. -/
theorem third_loop (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hn : ws.size = 2 * n ∧ ss.size = 2 * n) (hn8 : n < 2 ^ 64) {a b : E} : ∀ (t j : Nat) {st : MachineState}, t + j + 1 = n → Tabs' st.data → st.pc = Host.addrOf (k + 5713) →
    reg st.data .r9 = BitVec.ofNat 64 (40 + 48 * j) → reg st.data .r12 = BitVec.ofNat 64 (n - j) → reg st.data .rax = lwk 2 a → reg st.data .rdi = lwk 0 b → reg st.data .rsi = lwk 1 b → reg st.data .rdx = lwk 2 b →
    X2 st.data .mm0 (lwk 0 a) (lwk 1 a) → (∃ x y, X2 st.data .mm1 x y) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5827) ∧ Tabs' st'.data ∧ reg st'.data .rax = lwk 2 a ∧ reg st'.data .rdi = lwk 0 b ∧ reg st'.data .rsi = lwk 1 b ∧ reg st'.data .rdx = lwk 2 b ∧
      X2 st'.data .mm0 (lwk 0 a) (lwk 1 a) ∧ ∃ x y, X2 st'.data .mm1 x y) st := by
  intro t
  induction t with
  | zero => ?_
  | succ t ih => ?_
  all_goals
    intro j st ht h hpc h1 h2 h3 h4 h5 h6 h7 ⟨x, y, h8⟩
    have hj : j < n := by omega
    refine h.go hE hS hp hn hj (i := 5713) (o := 40) (o' := 40) rfl (regs := [(.r9, .var 24), (.r12, .var 25), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44), (.r8, .var 47)]) (vregs := [(.mm0, [.var 26, .var 27]), (.mm1, [.var 45, .var 46])])
      wP2 hpc (a := a) (b := b) (x := x) (y := y) (w := reg st.data .r8) ⟨h1, h2, h3, h4, h5, h6, rfl, trivial⟩ ⟨h7.ok rfl rfl, h8.ok rfl rfl, trivial⟩ (by decide +kernel) ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl h' ↦ ?_, fun st' hl h' ↦ ?_, trivial⟩
  all_goals
    have hz := left_zero hn8 hj rfl hl.2.1.1
  · exact absurd (hz.mpr (by clear * - ht; omega)) (by decide)
  · exact .done _ ⟨hl.2.2, h', tmpl_reg (st := st) hl (v := .var 28) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 42) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 43) (by decide +kernel),
      tmpl_reg (st := st) hl (v := .var 44) (by decide +kernel), lanes (x := .var 26) (y := .var 27) hl (by decide +kernel) rfl rfl, _, _, lanes (x := (vlaneAt ((wP2.S0.vreg .mm1).getD []) 0)) (y := (vlaneAt ((wP2.S0.vreg .mm1).getD []) 1)) hl (by decide +kernel) rfl rfl⟩
  · exact ih (j + 1) (by omega) h' hl.2.2 ((tmpl_reg (st := st) hl (v := .bin .add .W64 (.lit 48) (.var 24)) (by decide +kernel)).trans (step_add 40 48 j)) ((tmpl_reg (st := st) hl (v := .bin .sub .W64 (.var 25) (.lit 1)) (by decide +kernel)).trans (step_sub hj))
      (tmpl_reg (st := st) hl (v := .var 28) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .var 42) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .var 43) (by decide +kernel))
      (tmpl_reg (st := st) hl (v := .var 44) (by decide +kernel)) (lanes (x := .var 26) (y := .var 27) hl (by decide +kernel) rfl rfl) ⟨_, _, lanes (x := (vlaneAt ((wP2.S0.vreg .mm1).getD []) 0)) (y := (vlaneAt ((wP2.S0.vreg .mm1).getD []) 1)) hl (by decide +kernel) rfl rfl⟩
  · have := hz.mp rfl
    clear * - this ht
    omega

/-- **The second loop** (directives 5646 to 5713), from pair `j`, and then the third. -/
theorem second_loop (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hn : ws.size = 2 * n ∧ ss.size = 2 * n) (hn8 : n < 2 ^ 64) {a : E} : ∀ (t j : Nat) {st : MachineState}, t + j + 1 = n → Tabs' st.data → st.pc = Host.addrOf (k + 5646) →
    reg st.data .r12 = BitVec.ofNat 64 n → reg st.data .r8 = BitVec.ofNat 64 (40 + 48 * j) → reg st.data .r9 = BitVec.ofNat 64 (n - j) → reg st.data .rax = lwk 2 a → X2 st.data .mm0 (lwk 0 a) (lwk 1 a) →
    reg st.data .rdi = lwk 0 (sumTo j (term2 ws ss)) → reg st.data .rsi = lwk 1 (sumTo j (term2 ws ss)) → reg st.data .rdx = lwk 2 (sumTo j (term2 ws ss)) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5827) ∧ Tabs' st'.data ∧ reg st'.data .rax = lwk 2 a ∧ reg st'.data .rdi = lwk 0 (sumTo n (term2 ws ss)) ∧ reg st'.data .rsi = lwk 1 (sumTo n (term2 ws ss)) ∧
      reg st'.data .rdx = lwk 2 (sumTo n (term2 ws ss)) ∧ X2 st'.data .mm0 (lwk 0 a) (lwk 1 a) ∧ ∃ x y, X2 st'.data .mm1 x y) st := by
  intro t
  induction t with
  | zero => ?_
  | succ t ih => ?_
  all_goals
    intro j st ht h hpc h1 h2 h3 h4 h5 h6 h7 h8
    have hj : j < n := by omega
    refine h.go hE hS hp hn hj (i := 5646) (o := 40) (o' := 40) rfl (regs := [(.r12, .var 23), (.r8, .var 24), (.r9, .var 25), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44)]) (vregs := [(.mm0, [.var 26, .var 27])])
      wP1 hpc (a := a) (b := sumTo j (term2 ws ss)) (x := 0) (y := 0) (w := 0) ⟨h1, h2, h3, h4, h6, h7, h8, trivial⟩ ⟨h5.ok rfl rfl, trivial⟩ (by decide +kernel) ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl h' ↦ ?_, fun st' hl h' ↦ ?_, trivial⟩
  all_goals
    have hz := left_zero hn8 hj rfl hl.2.1.1
    have hY := gx_eval (env := (pairT 5646 40 [(.r12, .var 23), (.r8, .var 24), (.r9, .var 25), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44)] [(.mm0, [.var 26, .var 27])]).envAt k
      (ghosts c.m0 2456 (pairG wb sb ws ss 40 n j a (sumTo j (term2 ws ss)) 0 0 0)) st.data) (g := 30) (x := ws.getD (2 * j) 0) (y := ws.getD (2 * j + 1) 0) (fun m hm ↦ by interval_cases m <;> rfl) (fun m hm ↦ by interval_cases m <;> rfl)
    have hD := gx_eval (env := (pairT 5646 40 [(.r12, .var 23), (.r8, .var 24), (.r9, .var 25), (.rax, .var 28), (.rdi, .var 42), (.rsi, .var 43), (.rdx, .var 44)] [(.mm0, [.var 26, .var 27])]).envAt k
      (ghosts c.m0 2456 (pairG wb sb ws ss 40 n j a (sumTo j (term2 ws ss)) 0 0 0)) st.data) (g := 36) (x := ss.getD (2 * j) 0) (y := ss.getD (2 * j + 1) 0) (fun m hm ↦ by interval_cases m <;> rfl) (fun m hm ↦ by interval_cases m <;> rfl)
    have v0 : reg st'.data .rdi = lwk 0 (sumTo (j + 1) (term2 ws ss)) := by
      rw [sumTo_succ]
      exact limbOk_eval hl (lv := 42) (by decide +kernel) (by decide) hY hD rfl
    have v1 : reg st'.data .rsi = lwk 1 (sumTo (j + 1) (term2 ws ss)) := by
      rw [sumTo_succ]
      exact limbOk_eval hl (lv := 43) (by decide +kernel) (by decide) hY hD rfl
    have v2 : reg st'.data .rdx = lwk 2 (sumTo (j + 1) (term2 ws ss)) := by
      rw [sumTo_succ]
      exact limbOk_eval hl (lv := 44) (by decide +kernel) (by decide) hY hD rfl
    have v3 : reg st'.data .rax = lwk 2 a := tmpl_reg (st := st) hl (v := .var 28) (by decide +kernel)
    have v4 : X2 st'.data .mm0 (lwk 0 a) (lwk 1 a) := lanes (x := .var 26) (y := .var 27) hl (by decide +kernel) rfl rfl
  · exact absurd (hz.mpr (by clear * - ht; omega)) (by decide)
  · rw [hz.mp rfl] at v0 v1 v2
    exact third_loop hE hS hp hn hn8 (n - 1) 0 (by clear * - hj; omega) h' hl.2.2 (tmpl_reg (st := st) hl (v := .lit 40) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .var 23) (by decide +kernel)) v3 v0 v1 v2 v4
      ⟨_, _, lanes (x := .lit 0) (y := .lit 0) hl (by decide +kernel) rfl rfl⟩
  · exact ih (j + 1) (by clear * - ht; omega) h' hl.2.2 (tmpl_reg (st := st) hl (v := .var 23) (by decide +kernel)) ((tmpl_reg (st := st) hl (v := .bin .add .W64 (.lit 48) (.var 24)) (by decide +kernel)).trans (step_add 40 48 j))
      ((tmpl_reg (st := st) hl (v := .bin .sub .W64 (.var 25) (.lit 1)) (by decide +kernel)).trans (step_sub hj)) v3 v4 v0 v1 v2
  · have := hz.mp rfl
    clear * - this ht
    omega

/-- **The first loop** (directives 5589 to 5646), from pair `j`, and then the others. -/
theorem first_loop (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (hn : ws.size = 2 * n ∧ ss.size = 2 * n) (hn8 : n < 2 ^ 64) : ∀ (t j : Nat) {st : MachineState}, t + j + 1 = n → Tabs' st.data → st.pc = Host.addrOf (k + 5589) →
    reg st.data .r12 = BitVec.ofNat 64 n → reg st.data .rdx = BitVec.ofNat 64 (16 + 48 * j) → reg st.data .rsi = BitVec.ofNat 64 (n - j) → reg st.data .rax = lwk 2 (sumTo j (term0 ws ss)) →
    X2 st.data .mm0 (lwk 0 (sumTo j (term0 ws ss))) (lwk 1 (sumTo j (term0 ws ss))) →
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5827) ∧ Tabs' st'.data ∧ reg st'.data .rax = lwk 2 (sumTo n (term0 ws ss)) ∧ reg st'.data .rdi = lwk 0 (sumTo n (term2 ws ss)) ∧
      reg st'.data .rsi = lwk 1 (sumTo n (term2 ws ss)) ∧ reg st'.data .rdx = lwk 2 (sumTo n (term2 ws ss)) ∧ X2 st'.data .mm0 (lwk 0 (sumTo n (term0 ws ss))) (lwk 1 (sumTo n (term0 ws ss))) ∧ ∃ x y, X2 st'.data .mm1 x y) st := by
  intro t
  induction t with
  | zero => ?_
  | succ t ih => ?_
  all_goals
    intro j st ht h hpc h1 h2 h3 h4 h5
    have hj : j < n := by omega
    refine h.go hE hS hp hn hj (i := 5589) (o := 16) (o' := 16) rfl (regs := [(.r12, .var 23), (.rdx, .var 24), (.rsi, .var 25), (.rax, .var 28)]) (vregs := [(.mm0, [.var 26, .var 27])])
      wP0 hpc (a := sumTo j (term0 ws ss)) (b := 0) (x := 0) (y := 0) (w := 0) ⟨h1, h2, h3, h4, trivial⟩ ⟨h5.ok rfl rfl, trivial⟩ (by decide +kernel) ⟨trivial, trivial, trivial⟩
      ⟨fun st' hl h' ↦ ?_, fun st' hl h' ↦ ?_, trivial⟩
  all_goals
    have hz := left_zero hn8 hj rfl hl.2.1.1
    have hY := gv_eval (env := (pairT 5589 16 [(.r12, .var 23), (.rdx, .var 24), (.rsi, .var 25), (.rax, .var 28)] [(.mm0, [.var 26, .var 27])]).envAt k
      (ghosts c.m0 2456 (pairG wb sb ws ss 16 n j (sumTo j (term0 ws ss)) 0 0 0 0)) st.data) (g := 30) (x := ws.getD (2 * j) 0) fun m hm ↦ by interval_cases m <;> rfl
    have hD := gv_eval (env := (pairT 5589 16 [(.r12, .var 23), (.rdx, .var 24), (.rsi, .var 25), (.rax, .var 28)] [(.mm0, [.var 26, .var 27])]).envAt k
      (ghosts c.m0 2456 (pairG wb sb ws ss 16 n j (sumTo j (term0 ws ss)) 0 0 0 0)) st.data) (g := 36) (x := ss.getD (2 * j) 0) fun m hm ↦ by interval_cases m <;> rfl
    have v3 : reg st'.data .rax = lwk 2 (sumTo (j + 1) (term0 ws ss)) := by
      rw [sumTo_succ]
      exact limbOk_eval hl (lv := 28) (by decide +kernel) (by decide) hY hD rfl
    have v4 : X2 st'.data .mm0 (lwk 0 (sumTo (j + 1) (term0 ws ss))) (lwk 1 (sumTo (j + 1) (term0 ws ss))) := by
      rw [sumTo_succ]
      exact lanesOk_eval hl (lv := 26) (by decide +kernel) hY hD rfl rfl
  · exact absurd (hz.mpr (by clear * - ht; omega)) (by decide)
  · rw [hz.mp rfl] at v3 v4
    exact second_loop hE hS hp hn hn8 (n - 1) 0 (by clear * - hj; omega) h' hl.2.2 (tmpl_reg (st := st) hl (v := .var 23) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .lit 40) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .var 23) (by decide +kernel)) v3 v4
      (tmpl_reg (st := st) hl (v := .lit 0) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .lit 0) (by decide +kernel)) (tmpl_reg (st := st) hl (v := .lit 0) (by decide +kernel))
  · exact ih (j + 1) (by clear * - ht; omega) h' hl.2.2 (tmpl_reg (st := st) hl (v := .var 23) (by decide +kernel)) ((tmpl_reg (st := st) hl (v := .bin .add .W64 (.lit 48) (.var 24)) (by decide +kernel)).trans (step_add 16 48 j))
      ((tmpl_reg (st := st) hl (v := .bin .sub .W64 (.var 25) (.lit 1)) (by decide +kernel)).trans (step_sub hj)) v3 v4
  · have := hz.mp rfl
    clear * - this ht
    omega

/-! ## The head and the stores -/

omit [Host] in
/-- A halved size. -/
theorem half64 {x : BitVec 64} {n : Nat} (hx : x.toNat = 2 * n) : BinOp.apply .shr .W64 x (BitVec.ofNat 64 1) = BitVec.ofNat 64 n := by
  have h : BinOp.apply .shr .W64 x (BitVec.ofNat 64 1) = x >>> 1 := ProverAsm.Bus.X64.ProductsInto.Kernel.shr64 _ (by decide)
  have := x.isLt
  rw [h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, hx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  omega

/-- **The three sums' stores** (directives 5827 to 5835). -/
theorem store_step (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : Tabs' st.data) (hpc : st.pc = Host.addrOf (k + 5827)) {a b : E} (h1 : reg st.data .rax = lwk 2 a) (h2 : reg st.data .rdi = lwk 0 b)
    (h3 : reg st.data .rsi = lwk 1 b) (h4 : reg st.data .rdx = lwk 2 b) (h5 : X2 st.data .mm0 (lwk 0 a) (lwk 1 a)) (h6 : ∃ x y, X2 st.data .mm1 x y) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5835) ∧ Tabs' st'.data ∧ BytesAt st'.data.dmem (bf c.m0 272) a.toBytes ∧ BytesAt st'.data.dmem (bf c.m0 320) b.toBytes) st := by
  obtain ⟨x, y, h6⟩ := h6
  let vs : List (BitVec 64) := [0, 0, 0, wb, sb, 0, 0, 0, lwk 0 a, lwk 1 a, lwk 2 a, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, lwk 0 b, lwk 1 b, lwk 2 b, x, y, reg st.data .r8]
  have hrs : atC.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  refine h.ctx.body.go (A := atC) (vs := vs) hE hS hp wC hrs trivial .nil hpc ⟨h.ctx.body.call.rsp.trans (body_rsp 2456), h.r15, h.rbx, h1, h2, h3, h4, rfl, trivial⟩ trivial trivial trivial
    ⟨hE.slotAt hS (o := 272) (by decide) (by decide), trivial⟩ ⟨h5.ok rfl rfl, h6.ok rfl rfl, trivial⟩ ⟨trivial, trivial⟩ ⟨fun st' hl _ ↦ .done _ ⟨hl.2.2, ?_⟩, trivial⟩
  obtain ⟨g1, g2⟩ := h.ctx.walk (wb := []) (bs := [(wb, 24 * ws.size), (sb, 24 * ss.size)]) (lim := [(0, 280, 352)]) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel) (fun p hp ↦ .inl (by rw [List.mem_singleton.mp hp]; decide))
    (fun b hb ↦ by cases hb) (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
  have e1 : Eqs st.data.dmem st'.data.dmem wb (24 * ws.toList.length) := Eqs.ofOwn g2.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_cons_self, rfl, le_rfl⟩)
  have e2 : Eqs st.data.dmem st'.data.dmem sb (24 * ss.toList.length) := Eqs.ofOwn g2.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, le_rfl⟩)
  have nw : ∀ o, o + 24 ≤ 2528 → NoWrap (bf c.m0 o) 24 := fun o ho ↦ by
    have h1 := bf_nat hE (by omega) (o := o) (by omega)
    have h2 := hE.args.wrap
    have h3 := hE.home.rsp.1
    unfold NoWrap
    rw [h1]
    clear * - h2 h3 hS ho
    omega
  refine ⟨⟨g1, e1.es h.weights, e2.es h.slots, tmpl_reg (st := st) hl (v := .var 21) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 22) (by decide +kernel), g2.fw h.capW (by decide) (by omega), g2.fw h.capS (by decide) (by omega),
    g2.fw h.round (by decide) (by omega), g2.fw h.halfW (by decide) (by omega), g2.fw h.halfS (by decide) (by omega)⟩, bytesOfWords (nw 272 (by decide)) fun m hm ↦ ?_, bytesOfWords (nw 320 (by decide)) fun m hm ↦ ?_⟩
  · have q : ∀ o, bf c.m0 272 + BitVec.ofNat 64 o = bf c.m0 (272 + o) := fun o ↦ bf_off c.m0 272 o
    rw [q]
    interval_cases m
    · exact fwout hrs hl (x := .var 26) (by decide +kernel) rfl
    · exact fwout hrs hl (x := .var 27) (by decide +kernel) rfl
    · exact fwout hrs hl (x := .var 28) (by decide +kernel) rfl
  · have q : ∀ o, bf c.m0 320 + BitVec.ofNat 64 o = bf c.m0 (320 + o) := fun o ↦ bf_off c.m0 320 o
    rw [q]
    interval_cases m
    · exact fwout hrs hl (x := .var 42) (by decide +kernel) rfl
    · exact fwout hrs hl (x := .var 43) (by decide +kernel) rfl
    · exact fwout hrs hl (x := .var 44) (by decide +kernel) rfl

/-- **From a round's head to the two scalars in the frame** (directives 5576 to 5835): no round has empty tables. -/
theorem sums_step (hE : AtEntry c) (hS : 2464 ≤ c.S) (hp : Placed balanceCode k) (h : AtRound c r F z Fs Cs wb sb pv s ws ss sp bytes σ' lines st.data) (hpc : st.pc = Host.addrOf (k + 5576)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 5835) ∧ AtSums c F z Fs Cs pv s sp bytes σ' lines r wb sb ws ss (2 ^ (3 - r)) st'.data) st := by
  have hr := h.range
  have h2 : 2 ^ (4 - r) = 2 * 2 ^ (3 - r) := by rw [show 4 - r = (3 - r) + 1 by omega, Nat.pow_succ]; omega
  have hn : ws.size = 2 * 2 ^ (3 - r) ∧ ss.size = 2 * 2 ^ (3 - r) := ⟨h.share.size.1.trans h2, h.share.size.2.trans h2⟩
  have hpos : 0 < 2 ^ (3 - r) := Nat.two_pow_pos _
  have hle : 2 ^ (3 - r) ≤ 8 := Nat.pow_le_pow_right (by decide) (show 3 - r ≤ 3 by omega)
  generalize 2 ^ (3 - r) = n at hn hpos hle ⊢
  have hctx : Ctx c F z Fs Cs pv s sp bytes σ' lines [(wb, 24 * ws.size), (sb, 24 * ss.size)] st.data :=
    ⟨by simpa only [rest0, List.append_assoc] using h.share.body, h.share.sent, h.share.words0, h.share.wPtr, h.share.cwPtr, h.share.point, h.share.claims, h.share.forms⟩
  let vs : List (BitVec 64) := [wb, sb, reg st.data .r12, reg st.data .rbp]
  have hrs : atH.regions (ghosts c.m0 2456 vs) = frameReg c.m0 2456 64 :: [] := rfl
  have q1 : BinOp.apply .shr .W64 (reg st.data .r12) (BitVec.ofNat 64 1) = BitVec.ofNat 64 n := half64 (h.r12.trans hn.1)
  have q2 : BinOp.apply .shr .W64 (reg st.data .rbp) (BitVec.ofNat 64 1) = BitVec.ofNat 64 n := half64 (h.rbp.trans hn.2)
  have hnn : (BitVec.ofNat 64 n).toNat = n := BackWalks.ofNat_lt (by omega)
  have mn : ∀ b : SBool, ∀ x y : Sym, x.eval (atH.envAt k (ghosts c.m0 2456 vs) st.data) = BitVec.ofNat 64 n → y.eval (atH.envAt k (ghosts c.m0 2456 vs) st.data) = BitVec.ofNat 64 n → (Sym.ite b x y).eval (atH.envAt k (ghosts c.m0 2456 vs) st.data) = BitVec.ofNat 64 n :=
    fun b x y hx hy ↦ by simp only [Sym.eval]; split <;> assumption
  refine hctx.body.go (A := atH) (vs := vs) hE hS hp wH hrs trivial .nil hpc ⟨hctx.body.call.rsp.trans (body_rsp 2456), h.r15, h.rbx, rfl, rfl, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨fun st' hl _ ↦ ?_, fun st' hl _ ↦ ?_, trivial⟩
  · have key : ∀ b : SBool, (SBool.cmp .eq .W64 (.bin .and .W64 (.ite b (.bin .shr .W64 (.var 21) (.lit 1)) (.bin .shr .W64 (.var 20) (.lit 1))) (.ite b (.bin .shr .W64 (.var 21) (.lit 1)) (.bin .shr .W64 (.var 20) (.lit 1)))) (.lit 0)).eval
        (atH.envAt k (ghosts c.m0 2456 vs) st.data) = true → False := fun b h ↦ by
      have e := mn b (.bin .shr .W64 (.var 21) (.lit 1)) (.bin .shr .W64 (.var 20) (.lit 1)) q2 q1
      simp only [SBool.eval, Sym.eval] at h
      simp only [Sym.eval] at e
      rw [e, and_self64] at h
      have := of_decide_eq_true (BackWalks.eq_zero h).symm
      omega
    exact (key _ hl.2.1.1).elim
  · obtain ⟨g1, g2⟩ := hctx.walk (wb := []) (bs := [(wb, 24 * ws.size), (sb, 24 * ss.size)]) (lim := [(0, 40, 48), (0, 64, 72)]) hE hS hrs trivial .nil hl (by decide +kernel) (by decide +kernel)
      (fun p hp ↦ .inl (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide)) (fun b hb ↦ by cases hb) (fun b hb ↦ ⟨hb, List.not_mem_nil⟩) (by decide)
    have e1 : Eqs st.data.dmem st'.data.dmem wb (24 * ws.toList.length) := Eqs.ofOwn g2.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_cons_self, rfl, le_rfl⟩)
    have e2 : Eqs st.data.dmem st'.data.dmem sb (24 * ss.toList.length) := Eqs.ofOwn g2.own (by rw [Array.length_toList]; exact .inr ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, le_rfl⟩)
    have ht : Tabs c F z Fs Cs pv s sp bytes σ' lines r wb sb ws ss n st'.data := ⟨g1, e1.es h.share.weights, e2.es h.share.slots, tmpl_reg (st := st) hl (v := .var 18) (by decide +kernel), tmpl_reg (st := st) hl (v := .var 19) (by decide +kernel), g2.fw h.weightsCap (by decide) (by omega),
      g2.fw h.slotsCap (by decide) (by omega), g2.fw h.round (by decide) (by omega), fwout hrs hl (x := .bin .shr .W64 (.var 20) (.lit 1)) (by decide +kernel) (show (BinOp.apply .shr .W64 (reg st.data .r12) (BitVec.ofNat 64 1)).toNat = n by rw [q1, hnn]),
      fwout hrs hl (x := .bin .shr .W64 (.var 21) (.lit 1)) (by decide +kernel) (show (BinOp.apply .shr .W64 (reg st.data .rbp) (BitVec.ofNat 64 1)).toNat = n by rw [q2, hnn])⟩
    have rm : ∀ {r : Reg64}, minOk wH.S1 r (.bin .shr .W64 (.var 21) (.lit 1)) (.bin .shr .W64 (.var 20) (.lit 1)) = true → reg st'.data r = BitVec.ofNat 64 n := fun {r} h1 ↦ let ⟨b, h2⟩ := minOk_reg h1
      (tmpl_reg (st := st) hl h2).trans (mn b _ _ q2 q1)
    refine (first_loop hE hS hp hn (by omega) (n - 1) 0 (by omega) ht hl.2.2 (rm (by decide +kernel)) (tmpl_reg (st := st) hl (v := .lit 16) (by decide +kernel)) (rm (by decide +kernel))
      (tmpl_reg (st := st) hl (v := .lit 0) (by decide +kernel)) (lanes (x := .lit 0) (y := .lit 0) hl (by decide +kernel) rfl rfl)).bind fun st2 ⟨p1, p2, p3, p4, p5, p6, p7, p8⟩ ↦ ?_
    exact (store_step hE hS hp p2 p1 p3 p4 p5 p6 p7 p8).mono fun st3 ⟨t1, t2, t3, t4⟩ ↦ ⟨t1, t2, t3, t4⟩

#guard_axioms sums_step

end

end

end ProverAsm.Bus.X64.Balance.CutState
