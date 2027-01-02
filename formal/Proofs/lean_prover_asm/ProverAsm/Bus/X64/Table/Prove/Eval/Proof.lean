module

public import ProverX64V3Clmul.Field.Powers.Exec
public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Eval.Walks
import all ProverAsm.Bus.X64.Table.Prove.Eval.Walks
import ProverAsm.Bus.X64.Table.Prove.Eval.Value
import all ProverAsm.Bus.X64.Table.Prove.Eval.Value
import ProverX64V3Clmul.Field.Powers.Mul
import ProverAsm.Heavy

/-!
# The round polynomial at the challenge (4697 to 1303 or 5066)

`evaluate`: from the tables bound to the head of the next round, or to the end of the rounds. The running claim is the round polynomial at the challenge, and the challenges' product has one factor more.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Eval

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverX64V3Clmul.Field.Powers (xr cl sp tq zS cT c2T tableLanes gSpillLo gSpillHi lo64 hi64 eval_xr eval_cT eval_c2T eval_tq eval_zS mul8_eq reduce_asm)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Prover ProverAsm.Contract.Bus
open ProverX64V3Clmul.Bus.TableSumcheckProve (jumpTargets)

set_option Elab.async false

/-! ## The polynomial -/

theorem polyEval_four : ∀ {l : List E} (x : E), l.length = 4 → polyEvalR l x = (((0 + l.getD 3 0) * x + l.getD 2 0) * x + l.getD 1 0) * x + l.getD 0 0
  | [a, b, c, d], x, _ => by simp [polyEvalR]

theorem roundPoly_length (zeta : List E) (i : Nat) (d : Driver) : (roundPoly zeta i d).length = 4 := by
  simp only [roundPoly, roundPolynomial]
  rfl

/-! ## The first product and the last -/

def chal0Ok (S : SState) : Bool := QuietAt S 8 [] && two S .mm10 (.var 22) (.var 23) && two S .mm0 (.var 24) (.var 24) && two S .mm1 (.var 24) (xr (.var 23) (.var 22)) && two S .mm2 (xr (.var 22) (.var 24)) (xr (.var 23) (.var 24)) &&
  two S .mm4 (z0 .clmul) (z1 .clmul) && two S .mm5 (z0 .clmulhi) (z1 .clmulhi) && two S .mm3 (z2 .clmul) (z2 .clmulhi)

theorem chal0_ok : chal0Ok wChal.S0 = true := by decide +kernel
theorem red1_ok : redOk wRed1.S0 = true := by decide +kernel
theorem red2_ok : redOk wRed2.S0 = true := by decide +kernel
theorem red3_ok : redOk wRed3.S0 = true := by decide +kernel
theorem mul2_ok : mulOk wMul2.S0 = true := by decide +kernel
theorem mul3_ok : mulOk wMul3.S0 = true := by decide +kernel
theorem mul4_ok : mulOk wMul4.S0 = true := by decide +kernel

def lastOk (S : SState) : Bool := QuietAt S 8 [(192, 208)] && tabOk S && two S .mm3 (f0 .clmul) (f1 .clmul) && two S .mm0 (f0 .clmulhi) (f1 .clmulhi) && two S .mm2 (e2 .clmul) (e2 .clmulhi) && decide (S.reg .rcx = some (tq 0)) &&
  decide (S.reg .rax = some (.var 35)) && decide (S.reg .rdx = some (.var 36)) && hasWord lastT S 0 200 (rT 0) && hasWord lastT S 0 208 (rT 1)

theorem last_ok : lastOk wLast.S0 = true := by decide +kernel

/-- The claim's high limb at the end. -/
def rC : Sym := xr (xr (.var 39) (zS (.var 42))) (xr (xr (.var 41) (.var 40)) (.bin .mul .W64 (zS (.var 42)) (.lit 8)))

def doneOk (S : SState) : Bool := QuietAt S 8 [(1888, 1904)] && decide (S.reg .rax = some rC) && decide (S.reg .rcx = some (.lit 1)) && decide (S.reg .rdx = some (.bin .add .W64 (.var 43) (.lit 1))) && decide (S.reg .rbx = some (.var 44)) &&
  decide (S.reg .r15 = some c2T) && hasWord doneT S 0 1896 (cT 0 (.var 31) (.var 33)) && hasWord doneT S 0 1904 (cT 1 (.var 32) (.var 34))

theorem done_ok : doneOk wDone.S0 = true := by decide +kernel

theorem eval_rC [Kraken.Labels] (env : Env) (h : env.vars 40 = gSpillOf (env.vars 42 >>> 60)) : rC.eval env = ProverAsm.Field.reduceHalves (env.vars 41) (env.vars 42) ^^^ env.vars 39 := by
  rw [← reduce_asm, ← h]
  simp only [rC, eval_xr, eval_zS, Sym.eval, BodyKit.mul64, mul8_eq]
  ac_rfl

section
variable [Host] {c : TCall} {k : Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {m : MachineData} {st : MachineState} {b : F192}

/-- The table of the reduction, in the image. -/
public theorem nib_word (he : Entry c) (H : HomeC c) {f : Nat} (hk : KeptC c f σ' lines own m) :
    Seen c.S c.m0 m.dmem (addrOf ".LCPI336_5", 16) ∧ (ByteWord m.dmem (addrOf ".LCPI336_5" + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 gSpillLo) ∧ ByteWord m.dmem (addrOf ".LCPI336_5" + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 gSpillHi)) ∧
      (addrOf ".LCPI336_5").toNat % 16 = 0 := by
  have ht : (".LCPI336_5", reduceNibbles) ∈ tableRodata := by simp [tableRodata, tableConsts]
  have hr : (addrOf ".LCPI336_5", 16) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht, rfl⟩))))
  obtain ⟨h1, h2⟩ := he.ro_seen H hk hr (Nat.succ_pos _)
  obtain ⟨hb, ha⟩ : TableDataAt c.m0.dmem (".LCPI336_5", reduceNibbles) := (he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ ht).1
  have hb : BytesAt c.m0.dmem (addrOf ".LCPI336_5") reduceNibbles := hb
  have key : ∀ j < 16, ∀ v, reduceNibbles[j]? = some v → m.dmem.get? (addrOf ".LCPI336_5" + BitVec.ofNat 64 j) = some v := fun j hj v hv ↦ by
    refine (h2 _ (inRange_lt' hj)).trans ((hb j hj).trans ?_)
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hv
    exact congrArg some e
  refine ⟨h1, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, ?_⟩
  · rw [show addrOf ".LCPI336_5" + BitVec.ofNat 64 0 = addrOf ".LCPI336_5" from BitVec.add_zero _]
    exact key i (by omega) _ ((by decide +kernel : ∀ i < 8, reduceNibbles[i]? = some (Sym.byteOf (BitVec.ofNat 64 gSpillLo) i)) i hi)
  · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact key (8 + i) (by omega) _ ((by decide +kernel : ∀ i < 8, reduceNibbles[8 + i]? = some (Sym.byteOf (BitVec.ofNat 64 gSpillHi) i)) i hi)
  · have e : tableAlign ".LCPI336_5" = 16 := by decide +kernel
    rw [show tableAlign (".LCPI336_5", reduceNibbles).1 = 16 from e] at ha
    exact ha

/-- **The first product**, of zero, with its reduction: the highest coefficient. -/
theorem first_step (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (hk : KeptC c (depth c.m0) σ' lines own m) (hbp : reg m .rbp = rspOf c.m0 - 8#64) {rk y : E} (hc : LowAt m.dmem (tf c.m0 2272) rk)
    (hl : FW c m 1824 (F192.ofE rk).c0.toNat ∧ FW c m 1952 (F192.ofE rk).c1.toNat ∧ FW c m 1632 (F192.ofE rk).c2.toNat) (hy : SplitAt m.dmem (tf c.m0 1664) (tf c.m0 2304) y) :
    Eventually (step1 Host.exe) (Mid c k σ' lines own m 4745 fun m ↦ Chal (F192.ofE rk) m ∧ Tab m ∧ Acc (0 + y) m) ⟨m, Host.addrOf (k + 4697)⟩ := by
  let b := F192.ofE rk
  let vs := gs 0 b ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ []
  have hrs : chalT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have h1 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 (2272 + 8)) 8 b.c1.toNat := by rw [gf_add]; exact hc.2
  have hS := chal0_ok
  simp only [chal0Ok, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := hS
  have hfirst : Eventually (step1 Host.exe) (Mid c k σ' lines own m 4721 fun m ↦ Chal b m ∧ Red3 .mm4 .mm5 .mm3 ⟨0, 0, 0⟩ m) ⟨m, Host.addrOf (k + 4697)⟩ := table_walk (st := ⟨m, _⟩) H hk hbp hp wChal hrs trivial trivial rfl rfl trivial
    ⟨frame_in H hrs (.of hl.2.1 rfl), frame_in H hrs (.of hl.1 rfl), frame_in H hrs (.of hl.2.2 rfl), frame_in H hrs (.of hc.1 rfl), frame_in H hrs (.of h1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := [(2272, 16)]) rfl (by decide)
    ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, s1, by omega, fun st1 hl1 _ k1 s ↦ .done _ ⟨hl1.2.2, k1, s, s.rbp.trans hbp,
      ⟨v2_of hl1.1 s2 rfl rfl, v2_of hl1.1 s3 rfl rfl, v2_of hl1.1 s4 rfl ((eval_xr _ _ _).trans (BitVec.xor_comm _ _)), v2_of hl1.1 s5 (eval_xr _ _ _) (eval_xr _ _ _)⟩,
      ⟨v2_of hl1.1 s6 (eval_z _).1.1 (eval_z _).1.2.1, v2_of hl1.1 s7 (eval_z _).2.1 (eval_z _).2.2.1, v2_of hl1.1 s8 (eval_z _).1.2.2 (eval_z _).2.2.2⟩⟩⟩, trivial⟩
  refine Eventually.bind hfirst fun st M ↦ ?_
  obtain ⟨hC, hR⟩ := M.val
  obtain ⟨n1, ⟨n2, n3⟩, n4⟩ := nib_word he H M.kept
  have hc0 : rangesClear [] [(1664, 16), (2304, 8)] = true := rfl
  have hy := split_keep hy (M.stay.same hc0 (by decide)) (M.stay.same hc0 (by decide))
  let u0 : F192Unreduced := ⟨0, 0, 0⟩
  let vs1 := gs (addrOf ".LCPI336_5") b ⟨0, 0, 0⟩ u0 (F192.ofE y) []
  have hrs1 : red1T.regions (gh c vs1) = frameReg c.m0 :: [(addrOf ".LCPI336_5", 16)] := rfl
  have hS := red1_ok
  simp only [redOk, Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩ := hS
  have y1 : ProverAsm.Runtime.WordAt st.data.dmem (gf c.m0 (1664 + 8)) 8 (F192.ofE y).c1.toNat := by rw [gf_add]; exact hy.1.2
  refine table_walk_of H M.kept M.rbp hp wRed1 hrs1 ⟨n1, trivial⟩ ⟨trivial, trivial⟩ M.pc rfl trivial ⟨frame_in H hrs1 (.of hy.1.1 rfl), frame_in H hrs1 (.of y1 rfl), frame_in H hrs1 (.of hy.2 rfl), n2, n3, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, s1, by omega, fun st1 hl1 _ k1 s ↦ .done _ ⟨hl1.2.2, k1, M.stay.trans s fun _ h ↦ h, s.rbp.trans M.rbp, chal_of hl1.1 s2 rfl, v2_of hl1.1 s3 rfl rfl, ?_⟩⟩, trivial⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact mem_of_allOf (chal_in (env := red1T.envAt k (gh c vs1) st.data) hC rfl) hp
    · exact mem_of_allOf (l := [(RegMm.mm4, [.var 31, .var 32]), (.mm5, [.var 33, .var 34]), (.mm3, [.var 35, .var 36])]) (P := fun p : RegMm × List Sym ↦ VecOk _ p.2 (st.data.zmms.get512 p.1))
        ⟨vecOk_two hR.lo rfl rfl, vecOk_two hR.hi rfl rfl, vecOk_two hR.third rfl rfl, trivial⟩ hp
  · rw [List.mem_singleton.mp hp]
    show ((addrOf ".LCPI336_5" + BitVec.ofInt 64 0) &&& 15#64).toNat < 1
    rw [show addrOf ".LCPI336_5" + BitVec.ofInt 64 0 = addrOf ".LCPI336_5" from BitVec.add_zero _, BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.lt_one_iff.mpr n4
  · obtain ⟨a0, a1, a2⟩ := limbs_add 0 y
    have hu : u0.reduce = F192.ofE 0 := reduce_zero
    rw [reduce_words] at hu
    unfold Acc
    rw [a0, a1, a2, ← hu]
    exact ⟨v2_of hl1.1 s4 (eval_rT _ (j := 0) (by decide)) (eval_rT _ (j := 1) (by decide)), (hl1.1.regs _ _ s5).trans (eval_rA _)⟩

/-- The places after this stretch. -/
@[expose] public def Next (c : TCall) (k r : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (st : MachineState) : Prop :=
  At k 1303 (RoundCut c (r + 1) σ' lines P (nextDriver c.a.zeta (varAt c.a r) d rk) sp bytes pv) st ∨
    (r + 1 = c.a.n ∧ At k 5066 (FinalCut c σ' lines P (nextDriver c.a.zeta (varAt c.a r) d rk) sp bytes pv) st)

omit [Host] in
/-- The run of the driver, a round later. -/
theorem run_succ {r : Nat} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} (h : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp, bytes)) :
    transcriptRun (driverAt c.a (r + 1)) c.a.ps.sponge = some (nextDriver c.a.zeta (varAt c.a r) d rk, sp, bytes) := by
  rw [driverAt_succ, transcriptRun_bind, h]
  simp only [transcriptRun, Option.bind_some, Option.map_some, List.append_nil]

/-- **The double words of the product for `k`** (4884), the value's low limbs stored. `x` is the value, `u` the double words of its last product, `v` those of `k`'s. -/
structure LastAt (c : TCall) (k : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) (x : E) (u v : F192Unreduced) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 4884)
  kept : KeptC c (depth c.m0) σ' lines own st.data
  stay : Stay c [(192, 208)] own m st.data
  rbp : reg st.data .rbp = rspOf c.m0 - 8#64
  tab : Tab st.data
  red : Red3 .mm3 .mm0 .mm2 v st.data
  rcx : reg st.data .rcx = gSpillOf (hi64 u.d2 >>> 60)
  rax : reg st.data .rax = lo64 u.d2
  rdx : reg st.data .rdx = hi64 u.d2
  low : LowAt st.data.dmem (tf c.m0 192) x

omit [Host] in
theorem word8 {d : DataMem} {o v : Nat} (h : ProverAsm.Runtime.WordAt d (tf c.m0 o + 8#64) 8 v) : ProverAsm.Runtime.WordAt d (gf c.m0 (o + 8)) 8 v := by
  rw [gf_add]
  exact h

/-- **The last reduction for the value, and the product for `k`** (4851 to 4884). -/
theorem last_step (H : HomeC c) (hp : Placed tableCode k) {u : F192Unreduced} {x y kv rk : E} (hu : u.reduce = F192.ofE x) (M : Mid c k σ' lines own m 4851 (fun m ↦ Chal (F192.ofE rk) m ∧ Tab m ∧ Red3 .mm6 .mm4 .mm3 u m) st)
    (hy : SplitAt st.data.dmem (tf c.m0 1984) (tf c.m0 2016) y) (hk : KarAt st.data.dmem (tf c.m0 1888) (tf c.m0 2048) (tf c.m0 2080) kv) :
    Eventually (step1 Host.exe) (LastAt c k σ' lines own m (x + y) u (mulUnreduced (F192.ofE kv) (F192.ofE rk))) st := by
  obtain ⟨hC, hT, hR⟩ := M.val
  rw [reduce_words] at hu
  obtain ⟨a0, a1, -⟩ := limbs_add x y
  let vs := gs 0 (F192.ofE rk) (F192.ofE kv) u (F192.ofE y) []
  have hrs : lastT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have hO := last_ok
  simp only [lastOk, Bool.and_eq_true, decide_eq_true_eq] at hO
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩ := hO
  refine table_walk H M.kept M.rbp hp wLast hrs trivial trivial M.pc rfl trivial
    ⟨frame_in H hrs (.of hy.1.1 rfl), frame_in H hrs (.of (word8 hy.1.2) rfl), frame_in H hrs (.of hk.1.1.1 rfl), frame_in H hrs (.of (word8 hk.1.1.2) rfl), frame_in H hrs (.of hk.1.2 rfl),
      frame_in H hrs (.of (word8 hk.2.1) (congrArg BitVec.toNat (eval_xr _ _ _))), frame_in H hrs (.of hk.2.2.1 (congrArg BitVec.toNat (eval_xr _ _ _))), frame_in H hrs (.of (word8 hk.2.2.2) (congrArg BitVec.toNat (eval_xr _ _ _))), trivial⟩
    trivial trivial (fun p hp ↦ ?_) (bs := [(192, 16), (1888, 16), (2080, 16), (2048, 16)]) rfl (by decide) ⟨trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(192, 208)], depth c.m0, s1, by omega, fun st7 hl7 _ k7 w7 ↦ .done _ ⟨hl7.2.2, k7, M.stay.trans w7 fun _ h ↦ h, w7.rbp.trans M.rbp, v2_of hl7.1 s2 rfl rfl,
      ⟨v2_of hl7.1 s3 ((eval_f _ _).1.trans (eval_lo _).1) ((eval_f _ _).2.trans (eval_lo _).2.1), v2_of hl7.1 s4 ((eval_f _ _).1.trans (eval_hi _).1) ((eval_f _ _).2.trans (eval_hi _).2.1),
        v2_of hl7.1 s5 (eval_lo _).2.2 (eval_hi _).2.2⟩, (hl7.1.regs _ _ s6).trans (eval_tq _), hl7.1.regs _ _ s7, hl7.1.regs _ _ s8, ?_, ?_⟩⟩, trivial⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact mem_of_allOf (chal_in (env := lastT.envAt k (gh c vs) st.data) hC rfl) hp
    · exact mem_of_allOf (l := [(RegMm.mm6, [.var 31, .var 32]), (.mm4, [.var 33, .var 34]), (.mm3, [.var 35, .var 36]), (.mm9, tableLanes)]) (P := fun p : RegMm × List Sym ↦ VecOk _ p.2 (st.data.zmms.get512 p.1))
        ⟨vecOk_two hR.lo rfl rfl, vecOk_two hR.hi rfl rfl, vecOk_two hR.third rfl rfl, vecOk_two hT rfl rfl, trivial⟩ hp
  · have := tmpl_word H hrs hl7 (o := 192) s9
    rw [show (rT 0).eval (lastT.envAt k (gh c vs) st.data) = (F192.ofE (x + y)).c0 from (eval_rT _ (j := 0) (by decide)).trans (by rw [a0, ← hu]; rfl)] at this
    exact this
  · have := tmpl_word H hrs hl7 (o := 200) s10
    rw [show (rT 1).eval (lastT.envAt k (gh c vs) st.data) = (F192.ofE (x + y)).c1 from (eval_rT _ (j := 1) (by decide)).trans (by rw [a1, ← hu]; rfl)] at this
    rw [show tf c.m0 192 + 8#64 = gf c.m0 200 from (gf_add c.m0 192 8).symm]
    exact this

/-- **Both ends of this stretch**: the registers, the value and `k` at 1888. -/
structure EndAt (c : TCall) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (m : MachineData) (r : Nat) (x kv : E) (m' : MachineData) : Prop where
  kept : KeptC c (depth c.m0) σ' lines own m'
  stay : Stay c [(192, 208), (1888, 1904)] own m m'
  rdx : reg m' .rdx = BitVec.ofNat 64 (r + 1)
  rbx : reg m' .rbx = BitVec.ofNat 64 c.a.n
  rcx : reg m' .rcx = 1#64
  r15 : reg m' .r15 = (F192.ofE kv).c2
  rax : reg m' .rax = (F192.ofE x).c2
  claim : LowAt m'.dmem (tf c.m0 192) x
  k : LowAt m'.dmem (tf c.m0 1888) kv

/-- **The reduction of `k`'s product, and on** (4884 to 1303 or 5066). -/
theorem done_step (H : HomeC c) (hp : Placed tableCode k) {r : Nat} {u v : F192Unreduced} {x y z kv : E} (hz : z = x + y) (hu : u.reduce = F192.ofE x) (hv : v.reduce = F192.ofE kv) (M : LastAt c k σ' lines own m z u v st) (hr : r < c.a.n) (hn : c.a.n < 2 ^ 62)
    (n7 : FW c st.data 632 c.a.n) (r7 : FW c st.data 1928 r) (h7 : FW c st.data 2016 (F192.ofE y).c2.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ EndAt c σ' lines own m r z kv st'.data ∧ ((r + 1 < c.a.n ∧ st'.pc = Host.addrOf (k + 1303)) ∨ (r + 1 = c.a.n ∧ st'.pc = Host.addrOf (k + 5066)))) st := by
  subst hz
  rw [reduce_words] at hu hv
  obtain ⟨-, -, a2⟩ := limbs_add x y
  let vs := gs 0 ⟨0, 0, 0⟩ ⟨0, 0, 0⟩ v (F192.ofE y) [gSpillOf (hi64 u.d2 >>> 60), lo64 u.d2, hi64 u.d2, BitVec.ofNat 64 r, BitVec.ofNat 64 c.a.n]
  have hrs : doneT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have hO := done_ok
  simp only [doneOk, Bool.and_eq_true, decide_eq_true_eq] at hO
  obtain ⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩ := hO
  have both : ∀ {st8 : MachineState} {lf : Leaf}, lf.S = wDone.S0 → lf.Holds (doneT.envAt k (gh c vs) st.data) k st8 → KeptC c (depth c.m0) σ' lines own st8.data → Stay c [(1888, 1904)] own st.data st8.data →
      EndAt c σ' lines own m r (x + y) kv st8.data := fun {st8 lf} e hl k8 w8 ↦ by
    have tw := fun {o v} (hx : hasWord doneT lf.S 0 (o + 8) v = true) ↦ tmpl_word H hrs hl (o := o) (v := v) hx
    have hM := hl.1
    rw [e] at hM tw
    refine ⟨k8, M.stay.trans w8 fun _ h ↦ h, (hM.regs _ _ d4).trans ?_, hM.regs _ _ d5, hM.regs _ _ d3, (hM.regs _ _ d6).trans ((eval_c2T _).trans (by rw [← hv]; rfl)), (hM.regs _ _ d2).trans ((eval_rC _ rfl).trans (by rw [a2, ← hu]; rfl)),
      low_keep M.low (Stay.same w8 (rs := [(192, 16)]) (by decide) (by decide)), ?_, ?_⟩
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1) = _
      rw [add64, ← BitVec.ofNat_add]
    · have := tw (o := 1888) d7
      rw [show (cT 0 (.var 31) (.var 33)).eval (doneT.envAt k (gh c vs) st.data) = (F192.ofE kv).c0 from (eval_cT _ (j := 0) (by decide)).trans (by rw [← hv]; rfl)] at this
      exact this
    · have := tw (o := 1896) d8
      rw [show (cT 1 (.var 32) (.var 34)).eval (doneT.envAt k (gh c vs) st.data) = (F192.ofE kv).c1 from (eval_cT _ (j := 1) (by decide)).trans (by rw [← hv]; rfl)] at this
      rw [show tf c.m0 1888 + 8#64 = gf c.m0 1896 from (gf_add c.m0 1888 8).symm]
      exact this
  refine table_walk H M.kept M.rbp hp wDone hrs trivial trivial M.pc rfl ⟨M.rcx, M.rax, M.rdx, trivial⟩
    ⟨frame_in H hrs (.ofNat r7), frame_in H hrs (.of h7 rfl), frame_in H hrs (.ofNat n7), trivial⟩ trivial trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm3, [.var 31, .var 32]), (.mm0, [.var 33, .var 34]), (.mm2, [.var 35, .var 36]), (.mm9, tableLanes)]) (P := fun p : RegMm × List Sym ↦ VecOk _ p.2 (st.data.zmms.get512 p.1))
        ⟨vecOk_two M.red.lo rfl rfl, vecOk_two M.red.hi rfl rfl, vecOk_two M.red.third rfl rfl, vecOk_two M.tab rfl rfl, trivial⟩ hp) (bs := [(1888, 16)]) rfl (by decide) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(1888, 1904)], depth c.m0, d1, by omega, fun st8 hl8 _ k8 w8 ↦ .done _ ⟨both rfl hl8 k8 w8, .inl ⟨?_, hl8.2.2⟩⟩⟩,
      ⟨8, [(1888, 1904)], depth c.m0, d1, by omega, fun st8 hl8 _ k8 w8 ↦ .done _ ⟨both rfl hl8 k8 w8, .inr ⟨?_, hl8.2.2⟩⟩⟩, trivial⟩
  all_goals
    have hc := hl8.2.1.1
    change (!CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 c.a.n)) = _ at hc
    rw [add64, ← BitVec.ofNat_add, eq64] at hc
    have ex : BitVec.ofNat 64 (r + 1) = BitVec.ofNat 64 c.a.n ↔ r + 1 = c.a.n := ⟨fun hx ↦ by rw [← ofNat_word (show r + 1 < 2 ^ 64 by omega), hx, ofNat_word (by omega)], fun hx ↦ by rw [hx]⟩
    simp only [Bool.not_eq_true', Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, ex] at hc
    omega

/-- **The claim and the challenges' product after a round**, and on to the next one or to the end of the rounds. -/
public theorem evaluate {r : Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) :
    Stretch k 4697 (BoundCut c r σ' lines P d rk sp bytes pv) (Next c k r σ' lines P d rk sp bytes pv) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.rounds.body.keptC H
  have hn := he.small
  have hD := h.drawn
  have hsz := he.drawn_sizes h.lt h.run
  refine Eventually.bind (first_step he H hp hk h.rounds.body.rbp hD.challenge.2 hD.limbs hD.h3) fun st1 M1 ↦ Eventually.bind (mul_step H hp wMul2 mul2_ok M1) fun st2 M2 ↦
    Eventually.bind (red_step H hp wRed2 red2_ok (reduce_mul _ _) M2 (hD.stay M2.stay).h2) fun st3 M3 ↦ Eventually.bind (mul_step H hp wMul3 mul3_ok M3) fun st4 M4 ↦
    Eventually.bind (red_step H hp wRed3 red3_ok (reduce_mul _ _) M4 (hD.stay M4.stay).h1) fun st5 M5 ↦ Eventually.bind (mul_step H hp wMul4 mul4_ok M5) fun st6 M6 ↦
    Eventually.bind (last_step H hp (reduce_mul _ _) M6 (hD.stay M6.stay).h0 (hD.stay M6.stay).k) fun st7 M7 ↦ ?_
  have hc7 : rangesClear [(192, 208)] [(1928, 8), (2016, 8), (632, 8)] = true := by decide
  refine Eventually.bind (done_step H hp rfl (reduce_mul _ _) (reduce_mul _ _) M7 h.lt (by omega) (word_same h.rounds.words0.n (M7.stay.same hc7 (by decide))) (word_same h.round (M7.stay.same hc7 (by decide)))
    (word_same hD.h0.2 (M7.stay.same hc7 (by decide)))) fun st8 ⟨M8, hend⟩ ↦ ?_
  have hpv : ∀ b ∈ pv.block 1, b ∈ P.blocks c.a.n ++ pv.block 1 := fun _ hb ↦ List.mem_append_right _ hb
  have hcw : rangesClear [(192, 208), (1888, 1904)] [(1872, 16), (1272, 8)] = true := by decide
  have hcl := polyEval_four rk (roundPoly_length c.a.zeta (varAt c.a r) d)
  have h6 : (nextDriver c.a.zeta (varAt c.a r) d rk).tables.length ≤ 6 := by
    show ((roundMsg c.a.zeta (varAt c.a r) d).2.1.map _).length ≤ 6
    rw [List.length_map, hsz.2.1]
  have b1 := h.rounds.stay (h.rounds.body.stay he H M8.stay M8.kept hpv) M8.stay h6 hsz.2.2.le fun _ hb ↦ List.mem_append_left _ hb
  rcases hend with ⟨hlt, hpc⟩ | ⟨hlt, hpc⟩
  · refine .done _ (.inl (.inl ⟨hpc, hlt, run_succ h.run, b1, M8.rdx, M8.rbx, M8.rcx, ⟨M8.k, ?_, split_keep hD.waiting (M8.stay.same hcw (by decide)) (M8.stay.same hcw (by decide))⟩, M8.r15, ?_⟩))
    · have := M8.claim
      rw [← hcl] at this
      exact this
    · exact M8.rax.trans (by rw [← hcl]; rfl)
  · refine .done _ (.inl (.inr ⟨hlt, hpc, ?_, ⟨?_, b1.words0, b1.words1, ?_, b1.chi⟩, M8.rbx⟩))
    · rw [← hlt]
      exact run_succ h.run
    · rw [List.append_nil]
      exact b1.body
    · have := b1.tables
      rw [hlt] at this
      exact this

#guard_axioms evaluate

end

end ProverAsm.Bus.X64.Table.Prove.Eval
