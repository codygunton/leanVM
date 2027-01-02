module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.BodyKit.Scalar
public import ProverAsm.Bus.X64.Table.Prove.Mix.Poly
import ProverAsm.Bus.X64.Table.Prove.Mix.Shrink
import ProverAsm.Bus.X64.Table.Prove.Send.Model
import ProverAsm.Bus.X64.Table.Prove.Window
import ProverAsm.Bus.X64.Table.Prove.ClaimKeep
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Table.Prove.Mix.SendWalks
import all ProverAsm.Bus.X64.Table.Prove.Mix.SendWalks
import ProverAsm.Model.Gkr.Vertical.Base
import ProverAsm.Transcript.X64Tier.Draw
import ProverAsm.Transcript.X64Tier.AddRoot
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy

/-!
# The end of a round's message (2931 to 3402)

`mix`: from the messages' sums, the code halves the weights, computes the round's polynomial, sends three of its coefficients, draws the challenge and stores it in the point; or the proof's growth was refused.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Mix

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus (transcriptRun_bind)
open ProverAsm.Bus.X64.Table.Prove.Send (run_sendList)
open ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr psSize addScalarSym duplexSym duplexStack addScalarStack DuplexSpec duplexed)
open ProverAsm.Statement.Transcript (observed)
open ProverAsm.Mle (F192.ofE)
open ProverX64V3Clmul.Field.Inv (InvPre InvPost invStack)
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Runtime (AllocAbort)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

/-! ## Values -/

/-- The sum of an element with itself is zero. -/
theorem self_add (x : E) : x + x = 0 := by
  obtain ⟨a0, a1, a2⟩ := limbs_add x x
  rw [BitVec.xor_self] at a0 a1 a2
  have : F192.ofE (x + x) = F192.ofE 0 := by
    show (⟨(F192.ofE (x + x)).c0, (F192.ofE (x + x)).c1, (F192.ofE (x + x)).c2⟩ : FieldE.F192) = ⟨0#64, 0#64, 0#64⟩
    rw [a0, a1, a2]
  exact congrArg ProverAsm.FieldE.F192.toE this

/-- **The coefficients of the round's polynomial**, as the code computes them. -/
theorem poly_vals (p s z a u : E) : roundPolynomial (p, s) z a u = [(1 + z) * (ends z (a + u) p).1, a + mid z (a + u) p s, s + mid z (a + u) p s, s] := by
  have key : ∀ x y : E, a + ((1 + z) * s + x + y + s) + s = a + ((1 + z) * s + (x + y)) ∧ (1 + z) * s + x + y + s = s + ((1 + z) * s + (x + y)) := fun x y ↦ by
    have h := self_add s
    exact ⟨by linear_combination h, by ring⟩
  unfold roundPolynomial mid ends
  by_cases hz : z = 0
  · simp only [hz, ite_true]
    obtain ⟨k1, k2⟩ := key (a + u) p
    rw [hz] at k1 k2
    rw [k1, k2]
  · simp only [ite_eq_right hz]
    obtain ⟨k1, k2⟩ := key p ((a + u + (1 + z) * p) * z⁻¹)
    rw [k1, k2]

/-- **An element of a list in memory is written.** -/
theorem es_set {d d' : DataMem} {p : BitVec 64} {xs : List E} {j : Nat} {x : E} (h : Statement.Bus.EsAt d p xs) (hj : j < xs.length) (hx : BytesAt d' (off p (24 * j)) x.toBytes)
    (hs : ∀ i < 24 * xs.length, (i < 24 * j ∨ 24 * j + 24 ≤ i) → d'.get? (off p i) = d.get? (off p i)) : Statement.Bus.EsAt d' p (xs.set j x) := by
  refine ⟨by rw [List.length_set]; exact h.1, bytes_iff.mpr fun i hi t ht ↦ ?_⟩
  rw [List.length_set] at hi
  by_cases e : i = j
  · subst e
    simp only [List.getElem_set_self]
    exact hx t (by simpa only [List.getElem_set_self] using ht)
  · have ht' : t < 24 := ht
    have h1 := bytes_iff.mp h.2 i hi t (show t < 24 from ht')
    have h2 := hs (24 * i + t) (by omega) (by omega)
    rw [off, BitVec.ofNat_add, ← BitVec.add_assoc] at h2
    simp only [List.getElem_set_ne (Ne.symm e)]
    exact h2.trans h1

theorem ea_bytes {d : DataMem} {p : BitVec 64} {x : E} (h : EAt d p x) : BytesAt d p x.toBytes := limbs_at h.1 h.2.1 h.2.2

theorem bytes_ea {d : DataMem} {p : BitVec 64} {x : E} (h : BytesAt d p x.toBytes) : EAt d p x := words_of_bytes h

/-! ## The sends -/

section
variable [Host] {c : TCall} {k Sx : Nat} {σ2 : RtState} {lines : Nat → BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {m1 : MachineData} {s0 st : MachineState} {z : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **Between the sends**: RSP is `f` below the entry's, the transcript has the sponge `sp` and `bytes` more. Since `m1` the code left the blocks `l` and the frame but for `L`. -/
structure Snd (c : TCall) (f : Nat) (σ2 : RtState) (lines : Nat → BitVec 64 × Nat) (l : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (m1 : MachineData) (z : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (s0 st : MachineState) : Prop where
  kept : KeptC c f σ2 lines (l ++ pv.block 1) st.data
  stay : StayW c [] L l m1 st.data
  rbp : reg st.data .rbp = rspOf c.m0 - 8#64
  tr : TranscriptIn σ2 st.data.dmem (reg c.m0 .r8) c.a.ps sp bytes pv
  r14 : reg st.data .r14 = reg c.m0 .r8
  zeta : reg st.data .r15 = (F192.ofE z).c0 ∧ reg st.data .r12 = (F192.ofE z).c1 ∧ reg st.data .rbx = (F192.ofE z).c2
  reach : Reaches s0 st

/-- The proof is not too long. -/
theorem proof_lt {f : Nat} (hk : KeptC c f σ2 lines (l ++ pv.block 1) st.data) (hT : TranscriptIn σ2 st.data.dmem (reg c.m0 .r8) c.a.ps sp bytes pv) : (c.a.ps.proof ++ bytes).length < 2 ^ 61 := by
  have hle : (c.a.ps.proof ++ bytes).length ≤ pv.cap.toNat := hT.2.2.1.1.2.2.2
  by_cases h0 : pv.cap = 0
  · rw [h0] at hle
    exact Nat.lt_of_le_of_lt hle (by decide)
  · have := (own_live hk (b := (pv.ptr, 1 * pv.cap.toNat)) (List.mem_append_right _ (by unfold VecHdr.block; rw [ite_eq_right h0]; exact List.mem_singleton_self _))).2.2.2.1
    simp only [Nat.one_mul] at this
    omega

omit [Host] in
theorem scalar_sub : (((callsIn tableCode 0 tableCode.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).contains addScalarSym = true := by
  set_option maxRecDepth 100000 in decide +kernel

/-- **A scalar is sent.** -/
theorem send_step (he : Entry c) (H : HomeC c) (hadd : AddScalarAbort c.rt Sx) (hSx : addScalarStack Sx + 3840 + 112 ≤ c.S) (S : Snd c (depth c.m0 + 8) σ2 lines l L m1 z sp bytes pv s0 st) (hpc : st.pc = Kraken.label! addScalarSym)
    {i : Nat} (hret : retOf st.data = Host.addrOf (k + i)) (hdi : reg st.data .rdi = reg c.m0 .r8) {o : Nat} (hsi : reg st.data .rsi = gf c.m0 o) (ho : o + 24 ≤ 3840) {x : E} (hx : EAt st.data.dmem (tf c.m0 o) x) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + i) ∧ ∃ σ3 pv3, Snd c (depth c.m0) σ3 lines l L m1 z (observed sp x) (bytes ++ x.toBytes) pv3 s0 st') ∨ TableRefused k s0 st') st := by
  refine add_scalar_step (l1 := l) (l2 := []) H hadd hSx (he.ro.sub fun r hr ↦ List.mem_append_right _ (List.mem_append_right _ hr)) he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 (psIn c) (by rw [List.append_nil]; exact S.kept) hpc hdi hsi ho
    (ea_bytes hx) (proof_lt S.kept S.tr) S.tr S.reach (fun st2 hr2 hab ↦ .inr (refused_sub scalar_sub S.reach hpc hr2 hab)) fun st2 σ3 pv3 k2 a2 t2 ↦ .done _ (.inl ⟨a2.pc.trans hret, σ3, pv3, ?_⟩)
  rw [List.append_nil] at k2 a2
  have s2 : StayW c [] [] l st.data st2.data := .after a2
  exact ⟨k2, (S.stay.trans s2 fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil, s2.rbp.trans S.rbp, t2, (a2.regs .r14 rfl).trans S.r14,
    ⟨(a2.regs .r15 rfl).trans S.zeta.1, (a2.regs .r12 rfl).trans S.zeta.2.1, (a2.regs .rbx rfl).trans S.zeta.2.2⟩, a2.reach⟩

def nextOk (S : SState) (o : Nat) : Bool := QuietAt S 0 [] && decide (S.reg .rdi = some (.ptr 1 0)) && decide (S.reg .rsi = some (.ptr 0 ((o + 8 : Nat) : Int))) && decide (S.reg .r14 = some (.ptr 1 0)) && decide (S.reg .r15 = some (.var 50)) &&
  decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52))

omit [Host] in
theorem next1_ok : nextOk wNext1.S0 1584 = true := by decide +kernel
omit [Host] in
theorem next2_ok : nextOk wNext2.S0 1608 = true := by decide +kernel

/-- The ghosts of these templates. -/
def vsOf (f : Nat → BitVec 64) : List (BitVec 64) := (List.range 80).map fun j ↦ f (19 + j)

/-- **To the next send.** -/
theorem next_step (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (S : Snd c (depth c.m0) σ2 lines l L m1 z sp bytes pv s0 st) {i j o : Nat} (hpc : st.pc = Host.addrOf (k + i)) {Q : SState}
    (hw : run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [i + 3] i (nextT i).S = some [⟨[], Q, .call addScalarSym j⟩]) (hj : (nextT i).ret = j) (ok : nextOk Q o = true) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! addScalarSym ∧ retOf st'.data = Host.addrOf (k + j) ∧ reg st'.data .rdi = reg c.m0 .r8 ∧ reg st'.data .rsi = gf c.m0 o ∧ Snd c (depth c.m0 + 8) σ2 lines l L m1 z sp bytes pv s0 st') st := by
  let vs := vsOf fun i ↦ match i with | 19 => reg c.m0 .r8 | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | _ => 0
  have hps : (reg c.m0 .r8, psSize) ∈ ownWrites c := (psIn c).state
  have hrs : (nextT i).regions (gh c vs) = frameReg c.m0 :: [(reg c.m0 .r8, psSize)] := rfl
  simp only [nextOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩ := ok
  refine table_walk (A := nextT i) (lv := [⟨[], Q, .call addScalarSym j⟩]) H S.kept S.rbp hp hw hrs ⟨rw_seen H S.kept hps (Nat.succ_pos _), trivial⟩ ⟨trivial, trivial⟩ hpc rfl ⟨S.r14.trans (add_ofInt_zero _).symm, S.zeta.1, S.zeta.2.1, S.zeta.2.2, trivial⟩ trivial
    trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨by subst hj; rfl, trivial⟩ S.reach ⟨⟨0, [], depth c.m0 + 8, s1, by omega, fun st1 hl1 r1 k1 t1 ↦ .done _ ?_⟩, trivial⟩
  exact ⟨hl1.2.2.1, hl1.2.2.2, (tmpl_reg hl1 s2).trans (add_ofInt_zero _), (tmpl_reg hl1 s3).trans (frame_ptr H hrs o), k1,
    (S.stay.trans (t1.weak.sub fun _ h ↦ List.mem_append_left _ h) fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil, t1.rbp.trans S.rbp,
    t1.transcript he H S.tr k1 fun b hb ↦ ⟨List.mem_append_right _ hb, List.mem_append_right _ hb⟩, (tmpl_reg hl1 s4).trans (add_ofInt_zero _), ⟨tmpl_reg hl1 s5, tmpl_reg hl1 s6, tmpl_reg hl1 s7⟩, r1⟩

def tagOk (S : SState) : Bool := WinAt S 0 [] (1, 0, 8) && hasWord tagT S 1 0 (.lit 0) && decide (S.reg .rdi = some (.ptr 0 456)) && decide (S.reg .rsi = some (.ptr 1 0)) && decide (S.reg .r14 = some (.ptr 1 0)) &&
  decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52))

omit [Host] in
theorem tag_ok : tagOk wTag.S0 = true := by decide +kernel

/-- **To the draw** (3372 to the call of `duplex`): the code writes the tag again that says that no challenge waits. -/
theorem tag_step (he : Entry c) (H : HomeC c) (hp : Placed tableCode k) (S : Snd c (depth c.m0) σ2 lines l L m1 z sp bytes pv s0 st) (hpc : st.pc = Host.addrOf (k + 3372)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! duplexSym ∧ retOf st'.data = Host.addrOf (k + 3387) ∧ reg st'.data .rdi = gf c.m0 448 ∧ reg st'.data .rsi = reg c.m0 .r8 ∧ Snd c (depth c.m0 + 8) σ2 lines l L m1 z sp bytes pv s0 st') st := by
  let ps := reg c.m0 .r8
  let vs := vsOf fun i ↦ match i with | 19 => ps | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | _ => 0
  have hps : (ps, psSize) ∈ ownWrites c := (psIn c).state
  have hrs : tagT.regions (gh c vs) = frameReg c.m0 :: [(ps, psSize)] := rfl
  have hseen := rw_seen H S.kept hps (Nat.succ_pos _)
  have hpsw : NoWrap ps psSize := rw_wrap H hps
  have hsn : ∀ r ∈ [(ps, psSize)], Seen c.S c.m0 st.data.dmem r := fun r hr ↦ by rw [List.mem_singleton.mp hr]; exact hseen
  have tg := (fs_words S.tr.2.1 hseen.map S.tr.1).2
  have ok := tag_ok
  simp only [tagOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩ := ok
  simp only [WinAt, Bool.and_eq_true, decide_eq_true_eq] at s1
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, -⟩ := s1
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval (tagT.envAt k (gh c vs) st.data)) tagT.regs :=
    ⟨(S.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, S.rbp, S.r14.trans (add_ofInt_zero _).symm, S.zeta.1, S.zeta.2.1, S.zeta.2.2, trivial⟩
  refine tmpl_walk H S.kept hp wTag hrs hsn ⟨trivial, trivial⟩ hpc (fun _ hm ↦ mem_of_allOf hregs hm) (fun q hq ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨rfl, trivial⟩ S.reach ⟨fun st1 hl1 r1 ↦ .done _ ?_, trivial⟩
  · rw [List.mem_singleton.mp hq]
    exact .of tg rfl
  have e288 : psSize = 288 := rfl
  obtain ⟨k1, b1, f1, q1⟩ := leaf_put (f' := depth c.m0 + 8) H S.kept S.rbp hrs hsn ⟨trivial, trivial⟩ hl1 a1 (by omega) a2 (lim := [(1, 0, 8)]) a3 fun p hm ↦ by
    rw [List.mem_singleton.mp hm]
    refine ⟨by decide, fun b n hb ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, psSize) = some (b, n) from hb))
    exact ⟨by decide, fun q hq ↦ .inl ⟨_, hps, hq⟩⟩
  -- The bytes of the tag are the same.
  have tg1 : ProverAsm.Runtime.WordAt st1.data.dmem (ps + BitVec.ofNat 64 0) 8 0 := leaf_word hl1.1 s2 (show (tagT.regions (gh c vs))[1]? = some (ps, psSize) from rfl)
  have same : ∀ q, ¬ scratchRet c.m0 c.S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
    by_cases hx : ps.toNat ≤ q.toNat ∧ q.toNat < ps.toNat + 8
    · have e : q = ps + BitVec.ofNat 64 0 + BitVec.ofNat 64 (q.toNat - ps.toNat) := by
        apply BitVec.eq_of_toNat_eq
        unfold NoWrap at hpsw
        rw [show ps + BitVec.ofNat 64 0 = ps from BitVec.add_zero _, toNat_add_ofNat _ _ (by omega)]
        omega
      rw [e, tg1.byte (by omega), tg.byte (by omega)]
    · refine q1 q hq fun p hm b n hb ↦ ?_
      rw [List.mem_singleton.mp hm] at hb ⊢
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (ps, psSize) = some (b, n) from hb))
      exact hx
  have t1 : Stay c [] (l ++ pv.block 1) st.data st1.data := ⟨b1, f1, fun b hb q hq ↦ same q (S.kept.own_stk H hb hq), fun q hq ↦ same q fun hx ↦ H.stk_blocks hx (inl_reg hq)⟩
  exact ⟨hl1.2.2.1, hl1.2.2.2, (tmpl_reg hl1 s3).trans (frame_ptr H hrs 448), (tmpl_reg hl1 s4).trans (add_ofInt_zero _), k1,
    (S.stay.trans (t1.weak.sub fun _ h ↦ List.mem_append_left _ h) fun _ h ↦ h).more fun r hr ↦ (List.mem_append.mp hr).elim id fun hr ↦ absurd hr List.not_mem_nil, b1.trans S.rbp,
    t1.transcript he H S.tr k1 fun b hb ↦ ⟨List.mem_append_right _ hb, List.mem_append_right _ hb⟩, (tmpl_reg hl1 s5).trans (add_ofInt_zero _), ⟨tmpl_reg hl1 s6, tmpl_reg hl1 s7, tmpl_reg hl1 s8⟩, r1⟩

/-- **The challenge is drawn** (3387). -/
theorem duplex_call (he : Entry c) (H : HomeC c) (hD : DuplexSpec) (hSd : duplexStack + 3840 + 112 ≤ c.S) (S : Snd c (depth c.m0 + 8) σ2 lines l L m1 z sp bytes pv s0 st) (hpc : st.pc = Kraken.label! duplexSym)
    (hret : retOf st.data = Host.addrOf (k + 3387)) (hdi : reg st.data .rdi = gf c.m0 448) (hsi : reg st.data .rsi = reg c.m0 .r8) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 3387) ∧ EAt st'.data.dmem (tf c.m0 448) (challengeOf (duplexed sp).state) ∧ Snd c (depth c.m0) σ2 lines l (L ++ [(448, 472)]) m1 z (duplexed sp) bytes pv s0 st') st := by
  refine duplex_step (l1 := l) (l2 := []) (o := 448) H hD hSd (he.ro.sub fun r hr ↦ List.mem_append_right _ (List.mem_append_right _ hr)) he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2 (psIn c)
    (by rw [List.append_nil]; exact S.kept) hpc hdi (by decide) hsi S.tr S.reach fun st2 k2 a2 b2 t2 ↦ .done _ ⟨a2.pc.trans hret, bytes_ea b2, ?_⟩
  rw [List.append_nil] at k2 a2
  have s2 : StayW c [] [(448, 472)] (l ++ pv.block 1) st.data st2.data := .after a2
  exact ⟨k2, S.stay.trans (s2.sub fun _ h ↦ List.mem_append_left _ h) fun _ h ↦ h, s2.rbp.trans S.rbp, t2, (a2.regs .r14 rfl).trans S.r14,
    ⟨(a2.regs .r15 rfl).trans S.zeta.1, (a2.regs .r12 rfl).trans S.zeta.2.1, (a2.regs .rbx rfl).trans S.zeta.2.2⟩, a2.reach⟩

/-- The ranges of the frame that the store writes. -/
abbrev drawL : List (Nat × Nat) := [(2272, 2288), (1824, 1832), (1952, 1960), (1632, 1640)]

def drawOk (S : SState) : Bool := WinAt S 8 drawL (1, 0, 24) && decide (S.reg .r14 = some (.lit 10293942005418276)) && decide (S.reg .r15 = some (.var 50)) && decide (S.reg .r12 = some (.var 51)) && decide (S.reg .rbx = some (.var 52)) &&
  hasWord drawT S 1 0 (.var 62) && hasWord drawT S 1 8 (.var 63) && hasWord drawT S 1 16 (.var 64) && hasWord drawT S 0 2280 (.var 62) && hasWord drawT S 0 2288 (.var 63) && hasWord drawT S 0 1832 (.var 62) &&
  hasWord drawT S 0 1960 (.var 63) && hasWord drawT S 0 1640 (.var 64)

omit [Host] in
theorem draw_ok : drawOk wDraw.S0 = true := by decide +kernel

/-- **The challenge is stored** (3402): in the point at `q`, `n` coordinates, as coordinate `v`, and by limbs in the frame. -/
structure Stored (c : TCall) (k : Nat) (σ2 : RtState) (lines : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat)) (q : BitVec 64) (n v : Nat) (rk z : E) (m2 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 3402)
  kept : KeptC c (depth c.m0) σ2 lines own st.data
  stay : ∀ bs, (∀ x ∈ bs, x ∈ own) → (q, 24 * n) ∉ bs → Stay c drawL bs m2 st.data
  rest : ∀ i < 24 * n, (i < 24 * v ∨ 24 * v + 24 ≤ i) → st.data.dmem.get? (off q i) = m2.dmem.get? (off q i)
  here : EAt st.data.dmem (off q (24 * v)) rk
  low : LowAt st.data.dmem (tf c.m0 2272) rk
  limbs : FW c st.data 1824 (F192.ofE rk).c0.toNat ∧ FW c st.data 1952 (F192.ofE rk).c1.toNat ∧ FW c st.data 1632 (F192.ofE rk).c2.toNat
  r14 : reg st.data .r14 = 10293942005418276#64
  zeta : reg st.data .r15 = (F192.ofE z).c0 ∧ reg st.data .r12 = (F192.ofE z).c1 ∧ reg st.data .rbx = (F192.ofE z).c2

theorem draw_step (H : HomeC c) (hp : Placed tableCode k) {own : List (BitVec 64 × Nat)} (hk : KeptC c (depth c.m0) σ2 lines own st.data) (hbp : reg st.data .rbp = rspOf c.m0 - 8#64) (hpc : st.pc = Host.addrOf (k + 3387))
    (hz : reg st.data .r15 = (F192.ofE z).c0 ∧ reg st.data .r12 = (F192.ofE z).c1 ∧ reg st.data .rbx = (F192.ofE z).c2) {q : BitVec 64} {n v : Nat} (hmem : (q, 24 * n) ∈ own) (hv : v < n) (h3 : FW c st.data 576 (3 * v))
    (hq : FW c st.data 312 q.toNat) {rk : E} (hc : EAt st.data.dmem (tf c.m0 448) rk) : Eventually (step1 Host.exe) (Stored c k σ2 lines own q n v rk z st.data) st := by
  let vs := vsOf fun i ↦ match i with | 27 => off q (24 * v) | 50 => (F192.ofE z).c0 | 51 => (F192.ofE z).c1 | 52 => (F192.ofE z).c2 | 60 => BitVec.ofNat 64 (3 * v) | 61 => q | 62 => (F192.ofE rk).c0 | 63 => (F192.ofE rk).c1 | 64 => (F192.ofE rk).c2 | _ => 0
  have hrs : drawT.regions (gh c vs) = frameReg c.m0 :: [(off q (24 * v), 24)] := rfl
  have hsn : ∀ r ∈ [(off q (24 * v), 24)], Seen c.S c.m0 st.data.dmem r := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact (own_seen H hk hmem).part (o := 24 * v) (k := 24) (by simp only; omega) (by decide)
  have ok := draw_ok
  simp only [drawOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, w0⟩, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩, w7⟩ := ok
  have e8 : tf c.m0 448 + 8#64 = gf c.m0 456 := (gf_add c.m0 448 8).symm
  have e16 : tf c.m0 448 + 16#64 = gf c.m0 464 := (gf_add c.m0 448 16).symm
  have hregs : AllOf (fun q : Reg64 × Sym ↦ reg st.data q.1 = q.2.eval (drawT.envAt k (gh c vs) st.data)) drawT.regs :=
    ⟨(hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm, hbp, hz.1, hz.2.1, hz.2.2, trivial⟩
  have hwords : AllOf (fun w : Write ↦ ByteWord st.data.dmem ((drawT.envAt k (gh c vs) st.data).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval (drawT.envAt k (gh c vs) st.data))) drawT.words :=
    ⟨frame_in H hrs (.ofNat h3), frame_in H hrs (.of hq rfl), frame_in H hrs (.of hc.1 rfl), frame_in H hrs (.of (e8 ▸ hc.2.1) rfl), frame_in H hrs (.of (e16 ▸ hc.2.2) rfl), trivial⟩
  refine tmpl_walk H hk hp wDraw hrs hsn ⟨trivial, trivial⟩ hpc (fun _ hm ↦ mem_of_allOf hregs hm) (fun _ hm ↦ mem_of_allOf hwords hm) (fun _ h ↦ by cases h) (fun p hp ↦ ?_) (fun _ h ↦ by cases h)
    (frame_bounds H hrs (bs := [(448, 16), (2272, 16)]) (by decide)) ⟨trivial, trivial⟩ (Reaches.refl _) ⟨fun st1 hl1 _ ↦ .done _ ?_, trivial⟩
  · rw [List.mem_singleton.mp hp]
    show BinOp.add.apply .W64 q (BinOp.mul.apply .W64 (BitVec.ofNat 64 (3 * v)) (BitVec.ofNat 64 8)) = off q (24 * v) + BitVec.ofInt 64 0
    rw [mul64, add64, add_ofInt_zero, ← BitVec.ofNat_mul, show 3 * v * 8 = 24 * v by omega]
  obtain ⟨k1, t1, q1⟩ := win_leaf H hk hbp hrs hsn ⟨trivial, trivial⟩ hl1 s1 (f' := depth c.m0) (by omega) hmem (a := 24 * v) (n := 24) rfl (by simp only; omega) le_rfl
  have rw1 := fun {o v'} (hx : hasWord drawT wDraw.S0 1 o v' = true) ↦ leaf_word hl1.1 hx (show (drawT.regions (gh c vs))[1]? = some (off q (24 * v), 24) from rfl)
  have tw := fun {o v'} (hx : hasWord drawT wDraw.S0 0 (o + 8) v' = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v') hx
  have z0 : off q (24 * v) + BitVec.ofNat 64 0 = off q (24 * v) := BitVec.add_zero _
  refine ⟨hl1.2.2, k1, t1, fun i hi hx ↦ q1 i hi (by omega), ⟨z0 ▸ rw1 w0, rw1 w1, rw1 w2⟩, ⟨tw (o := 2272) w3, ?_⟩, ⟨tw (o := 1824) w5, tw (o := 1952) w6, tw (o := 1632) w7⟩, tmpl_reg hl1 s2, ⟨tmpl_reg hl1 s3, tmpl_reg hl1 s4, tmpl_reg hl1 s5⟩⟩
  rw [show tf c.m0 2272 + 8#64 = gf c.m0 2280 from (gf_add c.m0 2272 8).symm]
  exact tw (o := 2280) w4

/-! ## The whole stretch -/

omit [Host] in
/-- A run of the round to its challenge, from the run to the round. -/
theorem drawn_run {r : Nat} {d : Driver} {sp : Sponge} {bytes : List UInt8} (h : transcriptRun (driverAt c.a r) c.a.ps.sponge = some (d, sp, bytes)) (hg : sp.ground = none) {x0 x1 x2 x3 : E}
    (hx : roundPoly c.a.zeta (varAt c.a r) d = [x0, x1, x2, x3]) :
    transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, (challengeOf (duplexed (observed (observed (observed sp x0) x2) x3)).state)), duplexed (observed (observed (observed sp x0) x2) x3), bytes ++ x0.toBytes ++ x2.toBytes ++ x3.toBytes) := by
  have g3 : (observed (observed (observed sp x0) x2) x3).ground = none :=
    (ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans ((ProverAsm.Transcript.X64Tier.AddRoot.observed_ground _ _).trans hg))
  have e : (roundPoly c.a.zeta (varAt c.a r) d).eraseIdx 1 = [x0, x2, x3] := by rw [hx]; rfl
  have hs := ProverAsm.Transcript.X64Tier.sampled_none g3
  unfold drawnAt
  rw [transcriptRun_bind, h, Option.bind_some]
  dsimp only
  rw [e, transcriptRun_bind, run_sendList, Option.bind_some, transcriptRun_bind]
  simp only [List.foldl_cons, List.foldl_nil, Script.sampleE, transcriptRun, hs, Option.bind_some, Option.map_some, List.append_nil, List.flatMap_cons, List.flatMap_nil, List.append_assoc]

omit [Host] in
/-- A block that is in the first of two lists is not in the second. -/
theorem not_right {l1 l2 : List (BitVec 64 × Nat)} (h : (l1 ++ l2).Nodup) {b b' : BitVec 64 × Nat} (hb : b ∈ l1) (hb' : b' ∈ l2) : b' ≠ b := fun e ↦ (List.nodup_append.mp h).2.2 b hb b' hb' e.symm

/-- **The end of a round's message.** -/
public theorem mix {Sx r : Nat} {σ' : RtState} {P : Ptrs} {d : Driver} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} (he : Entry c) (hp : Placed tableCode k) (hinv : Spec (Kraken.label! invSym) InvPre InvPost)
    (hSi : invStack + 3840 + 112 ≤ c.S) (hadd : AddScalarAbort c.rt Sx) (hSx : addScalarStack Sx + 3840 + 112 ≤ c.S) (hD : DuplexSpec) (hSd : duplexStack + 3840 + 112 ≤ c.S) :
    Stretch k 2931 (MsgsCut c r σ' lines P d sp bytes pv) (At k 3402 fun m ↦ ∃ σ'' rk sp bytes pv, DrawnCut c r σ'' lines P d rk sp bytes pv m) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hR := h.rounds
  have hk := hR.body.keptC H
  have hlt := h.words.lt
  have hn := he.small
  obtain ⟨h6, hl⟩ := he.sizes hlt.le h.run
  have hzn : c.a.n ≤ c.a.zeta.length := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hv : varAt c.a r < c.a.n := by unfold varAt; omega
  have hsize : d.eqr.size < 2 ^ 56 := by
    have hp := he.pre
    rw [driverAt_eqr hp.2.2.2.2.2.1 (fun t ht ↦ ⟨(hp.2.2.2.2.2.2.2.2.1 t ht).2.2.1, (hp.2.2.2.2.2.2.2.2.1 t ht).2.2.2⟩) hzn hlt h.run, ProverAsm.Model.Gkr.size_eqTable, List.length_take, Nat.min_eq_left (by omega)]
    exact he.half_lt r
  obtain ⟨q1, q2, q3⟩ := hR.eqr
  have hnd := own_nodup hk
  have hnd1 := (List.nodup_append.mp hnd).1
  -- The weights' block, and the others.
  let Eb : BitVec 64 × Nat := (P.eqr.1, 24 * P.eqr.2)
  let bs := (P.blocks c.a.n ++ pv.block 1).filter (· ≠ Eb)
  have hE : 0 < P.eqr.2 → Eb ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter (fun r ↦ 0 < r.2) := fun h0 ↦ List.mem_filter.mpr ⟨.head _, decide_eq_true (show 0 < 24 * P.eqr.2 by omega)⟩
  have hCb : (P.chi, 24 * c.a.n) ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter (fun r ↦ 0 < r.2) := List.mem_filter.mpr ⟨.tail _ (.head _), decide_eq_true (show 0 < 24 * c.a.n by omega)⟩
  have pos : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, 0 < b.2 := fun b hb ↦ (own_live hk hb).2.2.2.2.1
  have hEpos : ∀ {b}, b ∈ P.blocks c.a.n ++ pv.block 1 → b = Eb → 0 < P.eqr.2 := fun hb e ↦ by have := pos _ hb; rw [e] at this; simp only [Eb] at this; omega
  have tabsIn : ∀ b ∈ P.tabs, b ∈ bs := fun b hb ↦ by
    have hm : b ∈ P.blocks c.a.n ++ pv.block 1 := List.mem_append_left _ (List.mem_append_left _ hb)
    exact List.mem_filter.mpr ⟨hm, by simpa using fun e ↦ not_right hnd1 hb (hE (hEpos hm e)) e.symm⟩
  have pvIn : ∀ b ∈ pv.block 1, b ∈ bs := fun b hb ↦ by
    have hm : b ∈ P.blocks c.a.n ++ pv.block 1 := List.mem_append_right _ hb
    exact List.mem_filter.mpr ⟨hm, by simpa using fun e ↦ not_right hnd (List.mem_append_right _ (hE (hEpos hm e))) hb e⟩
  have hCne : (P.chi, 24 * c.a.n) ≠ Eb := fun e ↦ by
    have h0 : 0 < P.eqr.2 := by have := congrArg Prod.snd e; simp only [Eb] at this; omega
    have := (List.nodup_append.mp hnd1).2.1
    rw [List.filter_cons, List.filter_cons] at this
    simp only [show decide (0 < 24 * P.eqr.2) = true from decide_eq_true (by omega), show decide (0 < 24 * c.a.n) = true from decide_eq_true (by omega), ite_true] at this
    exact (List.nodup_cons.mp this).1 (by rw [show (P.eqr.1, 24 * P.eqr.2) = (P.chi, 24 * c.a.n) from e.symm]; exact .head _)
  have hCown : (P.chi, 24 * c.a.n) ∈ P.blocks c.a.n ++ pv.block 1 := List.mem_append_left _ (List.mem_append_right _ hCb)
  have chiIn : (P.chi, 24 * c.a.n) ∈ bs := List.mem_filter.mpr ⟨hCown, by simpa using hCne⟩
  -- The weights.
  refine (eventually_reaches (shrink (p := P.eqr.1) (xs := d.eqr.toList) (cap := P.eqr.2) (bs := bs) H hp hk hR.body.rbp (by rw [Array.length_toList]; exact q1) hR.words1.eqr.2 (by rw [h.r11]; exact h.words.zetaM) q3.2 (by rw [Array.length_toList]; exact q2)
    (fun h0 ↦ List.mem_append_left _ (List.mem_append_right _ (hE h0))) (fun x hx ↦ (List.mem_filter.mp hx).1) (fun _ hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2 rfl) (by rw [Array.length_toList]; exact hsize))).bind fun st1 ⟨⟨pc1, M1⟩, r1⟩ ↦ ?_
  have t1 := M1.stay
  have qs := fun {o n : Nat} (hr : (o, n) ∈ [(1888, 16), (1872, 16), (1272, 8), (192, 16), (256, 8), (1664, 16), (440, 8), (1920, 8), (672, 8)]) ↦ t1.same (rs := [(1888, 16), (1872, 16), (1272, 8), (192, 16), (256, 8), (1664, 16), (440, 8), (1920, 8), (672, 8)]) (by decide) hr
  have m10 := M1.mm1 0 (by decide); have m11 := M1.mm1 1 (by decide); have m00 := M1.mm0 0 (by decide); have m01 := M1.mm0 1 (by decide)
  rw [h.endpoint.1] at m10; rw [h.endpoint.2] at m11; rw [h.highs.1] at m00; rw [h.highs.2] at m01
  have hin : CoefIn c d.k (roundMsg c.a.zeta (varAt c.a r) d).2.2 d.claim (roundMsg c.a.zeta (varAt c.a r) d).1.1 (roundMsg c.a.zeta (varAt c.a r) d).1.2 st1.data :=
    ⟨low_keep h.sums.k (qs (by decide)), split_keep h.sums.waiting (qs (by decide)) (qs (by decide)), ⟨low_keep h.sums.claim (qs (by decide)), word_same h.claimHi (qs (by decide))⟩,
      ⟨⟨m10, by rw [show tf c.m0 384 + 8#64 = gf c.m0 (384 + 8 * 1) from (gf_add c.m0 384 8).symm]; exact m11⟩, m00⟩, ⟨low_keep h.quadratic (qs (by decide)), m01⟩, word_same hR.words0.ps (qs (by decide))⟩
  -- The polynomial.
  have hzm : (reg c.m0 .rdx, 24 * c.a.zeta.length) ∈ inputs c ++ consts := List.mem_append_left _ (List.mem_append_left _ (.tail _ (.head _)))
  let z := c.a.zeta.getD (varAt c.a r) 0
  have hvz : varAt c.a r < c.a.zeta.length := by omega
  have hze : EAt st1.data.dmem (off (reg c.m0 .rdx) (24 * varAt c.a r)) z := by
    have hb := bytes_iff.mp he.pre.2.2.2.2.2.2.2.2.2.2.2.1.2 (varAt c.a r) hvz
    have hs := (he.ro_seen H M1.kept hzm (by simp only; omega)).2
    refine bytes_ea fun t ht ↦ ?_
    have ht' : t < 24 := ht
    have e : z = c.a.zeta[varAt c.a r] := by simp only [z, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvz, Option.getD_some]
    rw [hs _ (by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_lt' (by simp only; omega))]
    simp only [e] at ht ⊢
    exact hb t ht
  refine (eventually_reaches (coef (own := P.blocks c.a.n ++ pv.block 1) (z := z) he H hp hinv hSi pc1 M1.kept (t1.rbp.trans hR.body.rbp) (M1.r15.trans h.r15) M1.rax (by rw [Array.length_toList]; omega) (M1.r11.trans h.r11) (word_same hR.words2.last (qs (by decide)))
    (word_same hR.words2.zeta.len (qs (by decide))) (by omega) hin hzm (by simp only; omega) rfl hze)).bind fun st2 ⟨M2, r2⟩ ↦ ?_
  have t2 := M2.stay
  let mc := roundMsg c.a.zeta (varAt c.a r) d
  have hpoly : roundPoly c.a.zeta (varAt c.a r) d = _ := poly_vals mc.1.1 mc.1.2 z d.claim (d.k * mc.2.2)
  have T0 : TranscriptIn σ' m.dmem (reg c.m0 .r8) c.a.ps sp bytes pv := ⟨hR.body.ground, hR.body.ps⟩
  have T1 := t1.transcript he H T0 M1.kept fun b hb ↦ ⟨pvIn b hb, List.mem_append_right _ hb⟩
  have T2 := t2.transcript he H T1 M2.kept fun b hb ↦ ⟨List.mem_append_right _ hb, List.mem_append_right _ hb⟩
  have rbp2 := t2.rbp.trans (t1.rbp.trans hR.body.rbp)
  have S0 : Snd c (depth c.m0 + 8) σ' lines (P.blocks c.a.n) [] st2.data z sp bytes pv ⟨m, Host.addrOf (k + 2931)⟩ st2 := ⟨M2.kept, StayW.refl, rbp2, T2, M2.r14, M2.zeta, r1.trans r2⟩
  have hv2 : ∀ {f : Nat} {σ2 : RtState} {L : List (Nat × Nat)} {sp2 : Sponge} {b2 : List UInt8} {pv2 : VecHdr} {st : MachineState} {o : Nat} {x : E}, Snd c f σ2 lines (P.blocks c.a.n) L st2.data z sp2 b2 pv2 ⟨m, Host.addrOf (k + 2931)⟩ st →
      rangesClear L [(o, 24)] = true → EAt st2.data.dmem (tf c.m0 o) x → EAt st.data.dmem (tf c.m0 o) x := fun S hc hx ↦ ea_keep hx (S.stay.same hc (.head _))
  -- The sends and the draw.
  refine (send_step he H hadd hSx S0 M2.pc M2.ret M2.rdi M2.rsi (by decide) M2.s0).bind fun st3 h3 ↦ ?_
  rcases h3 with ⟨pc3, σ3, pv3, S3⟩ | hx
  rotate_left
  · exact .done _ (.inr hx)
  refine (next_step he H hp S3 pc3 wNext1 rfl next1_ok).bind fun st4 ⟨pc4, ret4, di4, si4, S4⟩ ↦ ?_
  refine (send_step he H hadd hSx S4 pc4 ret4 di4 si4 (by decide) (hv2 S4 (by decide) M2.s2)).bind fun st5 h5 ↦ ?_
  rcases h5 with ⟨pc5, σ5, pv5, S5⟩ | hx
  rotate_left
  · exact .done _ (.inr hx)
  refine (next_step he H hp S5 pc5 wNext2 rfl next2_ok).bind fun st6 ⟨pc6, ret6, di6, si6, S6⟩ ↦ ?_
  refine (send_step he H hadd hSx S6 pc6 ret6 di6 si6 (by decide) (hv2 S6 (by decide) M2.s3)).bind fun st7 h7 ↦ ?_
  rcases h7 with ⟨pc7, σ7, pv7, S7⟩ | hx
  rotate_left
  · exact .done _ (.inr hx)
  refine (tag_step he H hp S7 pc7).bind fun st8 ⟨pc8, ret8, di8, si8, S8⟩ ↦ ?_
  refine (duplex_call he H hD hSd S8 pc8 ret8 di8 si8).bind fun st9 ⟨pc9, c9, S9⟩ ↦ ?_
  -- All since the start, for the tables and the point.
  have chiB : (P.chi, 24 * c.a.n) ∈ P.blocks c.a.n := List.mem_append_right _ hCb
  have u9 := ((t1.weak.sub (bs' := P.tabs ++ [(P.chi, 24 * c.a.n)]) fun b hb ↦ (List.mem_append.mp hb).elim (tabsIn b) fun hb ↦ List.mem_singleton.mp hb ▸ chiIn).trans
    (t2.weak.sub (bs' := P.tabs ++ [(P.chi, 24 * c.a.n)]) fun b hb ↦ List.mem_append_left _ ((List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_singleton.mp hb ▸ chiB)) fun _ h ↦ h).trans
    (S9.stay.sub (bs' := P.tabs ++ [(P.chi, 24 * c.a.n)]) fun b hb ↦ (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_singleton.mp hb ▸ chiB) fun _ h ↦ h
  refine (draw_step (v := varAt c.a r) H hp S9.kept S9.rbp pc9 S9.zeta (List.mem_append_left _ chiB) hv (u9.word (os := [576]) (by decide) (.head _) h.triple) (u9.word (os := [312]) (by decide) (.head _) hR.words1.chi.1) c9).bind fun st10 M ↦ ?_
  have nd9 := own_nodup S9.kept
  let b9 := (P.blocks c.a.n ++ pv7.block 1).filter (· ≠ (P.chi, 24 * c.a.n))
  have t10 := M.stay b9 (fun x hx ↦ (List.mem_filter.mp hx).1) fun hx ↦ of_decide_eq_true (List.mem_filter.mp hx).2 rfl
  have tabs9 : ∀ b ∈ P.tabs, b ∈ b9 := fun b hb ↦ List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ hb), decide_eq_true fun e ↦ not_right hnd1 hb hCb e.symm⟩
  have pv9 : ∀ b ∈ pv7.block 1, b ∈ b9 := fun b hb ↦ List.mem_filter.mpr ⟨List.mem_append_right _ hb, decide_eq_true fun e ↦ not_right nd9 chiB hb e⟩
  have uT := (u9.sub (bs' := P.tabs) fun b hb ↦ List.mem_append_left _ hb).trans (t10.weak.sub (bs' := P.tabs) tabs9) fun _ h ↦ h
  have uC := (S9.stay.sub (bs' := []) fun _ h ↦ absurd h List.not_mem_nil).trans (t10.weak.sub (bs' := []) fun _ h ↦ absurd h List.not_mem_nil) fun _ h ↦ h
  have T10 := t10.transcript he H S9.tr M.kept fun b hb ↦ ⟨pv9 b hb, List.mem_append_right _ hb⟩
  have hsl : (shrinkEqHigh d.eqr).size = d.eqr.toList.length / 2 := by simp [shrinkEqHigh]
  have sE : Same st1.data.dmem st10.data.dmem P.eqr.1 (24 * P.eqr.2) := by
    by_cases h0 : 0 < P.eqr.2
    · have e1 := t2.blocks.same (b := Eb) (List.mem_append_left _ (List.mem_append_right _ (hE h0))) le_rfl
      have e2 := S9.stay.blocks.same (b := Eb) (List.mem_append_right _ (hE h0)) le_rfl
      have e3 := t10.blocks.same (b := Eb) (List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ (hE h0)), decide_eq_true hCne.symm⟩) le_rfl
      exact fun i hi ↦ (e3 i hi).trans ((e2 i hi).trans (e1 i hi))
    · intro i hi
      omega
  have hes1 := half_es q3.1 M1.half
  have hch := es_keep hR.chi (u9.blocks.same (b := (P.chi, 24 * c.a.n)) (List.mem_append_right _ (List.mem_singleton_self _)) (by simp only [hl]; exact le_rfl))
  have g := fun {o n : Nat} (hr : (o, n) ∈ [(1984, 16), (2016, 8), (2400, 16), (2432, 8), (2336, 16), (2368, 8), (1664, 16), (2304, 8), (1888, 16), (2048, 16), (2080, 16), (1296, 8)]) ↦
    uC.same (rs := [(1984, 16), (2016, 8), (2400, 16), (2432, 8), (2336, 16), (2368, 8), (1664, 16), (2304, 8), (1888, 16), (2048, 16), (2080, 16), (1296, 8)]) (by decide) hr
  have hlen6 := (roundMsg_length c.a.zeta (varAt c.a r) d).trans h6
  refine .done _ (.inl ⟨M.pc, σ7, _, _, _, pv7, drawn_run h.run hR.body.ground hpoly,
    ⟨⟨t10.rbp.trans S9.rbp, (kept_body H).mpr M.kept, T10.1, T10.2⟩, hR.words0.stay uT, hR.words1.stay uT, hR.words2.stay uT, tables_stay hR.tables hlen6.le uT fun _ h ↦ h, ⟨?_, ?_, es_keep hes1 (sE.head ?_)⟩, ?_⟩, h.words.stay uT,
    ⟨?_, ?_, ?_, ?_, kar_keep M2.kar (g (by decide)) (g (by decide)) (g (by decide)), split_keep h.sums.waiting (uT.same (rs := [(1872, 16)]) (by decide) (.head _)) (uT.same (rs := [(1272, 8)]) (by decide) (.head _)),
      ⟨ea_keep c9 (t10.same (rs := [(448, 24)]) (by decide) (.head _)), M.low⟩, M.limbs⟩, M.r14, M.zeta.1, M.zeta.2.1, M.zeta.2.2⟩)
  · rw [hsl]; exact word_same M2.half (g (by decide))
  · rw [hsl, Array.length_toList]; omega
  · rw [Array.length_toList, hsl, Array.length_toList]; omega
  · exact es_set hch (by omega) (ea_bytes M.here) fun i hi hx ↦ M.rest i (by rw [hl] at hi; exact hi) hx
  · rw [hpoly]; exact split_keep M2.h0 (g (by decide)) (g (by decide))
  · rw [hpoly]; exact split_keep M2.h1 (g (by decide)) (g (by decide))
  · rw [hpoly]; exact split_keep M2.h2 (g (by decide)) (g (by decide))
  · rw [hpoly]; exact ⟨low_keep hin.s.1 (fun i hi ↦ (g (o := 1664) (n := 16) (by decide) i hi).trans (t2.same (rs := [(1664, 16)]) (by decide) (.head _) i hi)), word_same M2.h3 (g (by decide))⟩

#guard_axioms mix

end

end ProverAsm.Bus.X64.Table.Prove.Mix
