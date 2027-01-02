module

public import ProverAsm.Bus.X64.Table.Prove.Msg.JobState
public import ProverAsm.Bus.X64.Table.Prove.Evals.Serial
public import ProverAsm.Bus.X64.Table.Jobs.ExpGather
import ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import ProverAsm.Bus.X64.Table.Jobs.ExpMem
import ProverAsm.Bus.X64.Table.Prove.Msg.HeldWalk
import ProverAsm.Bus.X64.Table.Prove.Msg.GrpsLoop
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Ceil
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# A table's first active round, fewer than eight rows a half: the columns' values (1641 to 1913)

Each column has both halves in one vector of eight base elements, the rest zero.

- `Sm`: what the code keeps while it builds such a state; the thread holds the buffer `p` of the vectors. `ValsTo`: the first vectors are there.
- `vals_alloc`: the buffer, or a refused allocation. The bound of a `Vec`'s capacity holds, and there is a column.
- `vals_turn`, `vals_loop`: the columns are copied. A column has two, four or eight rows, so no index of its slice fails.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols sliceOf colP colOf col_at)
open ProverAsm.Bus.X64.Table (WAt)
open ProverAsm.Bus.X64.Table.Exp (ValW)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

@[expose] public section

/-- Word `l` of the vector of column `t`. -/
def valW (c : TCall) (i t l : Nat) : BitVec 64 := ((colOf c i t).getD l 0).lane.toBitVec

/-- **The vectors of the first `k` columns** are in the buffer `p`. -/
def ValsTo (c : TCall) (i : Nat) (d : DataMem) (p : BitVec 64) (k : Nat) : Prop := ∀ t < k, ValW d (off p (64 * t)) (valW c i t)

/-- **While a state of one vector a column is built**: both `Vec`s of `entries`, its arguments, the buffer `p` of the columns' values; the thread holds `xb` besides. -/
structure Sm [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  ent : Ent c r i g q rs ((p, 64 * ncols c i) :: xb) σ' lines P d sp bytes pv m
  args : Args c r i P d m
  few : 2 ^ varAt c.a r < 8
  r13 : reg m .r13 = off (recOf P i) 56
  rbx : reg m .rbx = tf c.m0 704
  buf : FW c m 32 p.toNat ∧ FW c m 160 (ncols c i)
  align : p.toNat % 32 = 0

/-- **The head of the loop over the columns** (1833), `t` of them copied. -/
structure ColAt [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p : BitVec 64) (t : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  sm : Sm c r i g q rs p [] σ' lines P d sp bytes pv m
  lt : t < ncols c i
  vals : ValsTo c i m.dmem p t
  rax : reg m .rax = BitVec.ofNat 64 (8 + 16 * t)
  rcx : reg m .rcx = BitVec.ofNat 64 (ncols c i - t)
  r15 : reg m .r15 = sliceOf c i

/-- **All columns are copied** (1913). -/
structure ValsDone [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  sm : Sm c r i g q rs p [] σ' lines P d sp bytes pv m
  vals : ValsTo c i m.dmem p (ncols c i)

end

/-- What a turn leaves, for columns of `n` rows. -/
def colOk (n : Nat) (S : SState) : Bool :=
  (List.range 8).all (fun l ↦ hasWord (colT n) S 3 (8 * l) (if l < n then .var (30 + l) else .lit 0)) && decide (S.reg .rax = some (.bin .add .W64 (.lit 16) (.var 22))) && decide (S.reg .rcx = some (.bin .sub .W64 (.var 23) (.lit 1))) &&
    decide (S.reg .r15 = some (.var 24)) && decide (S.reg .rbx = some (.ptr 0 712)) && decide (S.reg .r12 = some (.reg .r12)) && decide (S.reg .r13 = some (.reg .r13)) && decide (S.reg .r14 = some (.reg .r14)) &&
    Bind.BindLeaf [(3, 64)] S 8 [] [(3, 0, 64)]

/-- The test at the end of a turn. -/
def colC : SBool := .not (.cmp .eq .W64 (.bin .sub .W64 (.var 23) (.lit 1)) (.lit 0))

public section

section
variable [Host] {c : TCall} {k r i t Sr : Nat} {g q p : BitVec 64} {rs : List (BitVec 64)} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem ValsTo.keep {d1 d2 : DataMem} {n : Nat} (h : ValsTo c i d1 p t) (hs : Same d1 d2 p n) (hn : 64 * t ≤ n) : ValsTo c i d2 p t := fun u hu l hl ↦
  (h u hu l hl).of_agree fun j hj ↦ (hs.part (64 * u) 64 (by omega)) (8 * l + j) (by omega)

/-- **`Sm` across a step.** -/
theorem Sm.stay (he : Entry c) (H : HomeC c) (h : Sm c r i g q rs p xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownE c i g q rs ((p, 64 * ncols c i) :: xb') P d pv) m')
    (hb : ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (h13 : reg m' .r13 = reg m .r13) (hbx : reg m' .rbx = reg m .rbx)
    (hc : (entClear L && clearAll L [352, 96, 1008, 1024, 896] && clearAll L [32, 160]) = true := by decide) : Sm c r i g q rs p xb' σ'' lines' P d sp bytes pv m' := by
  simp only [entClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, -⟩, c8⟩, c9⟩ := hc
  exact ⟨h.ent.stay he H s hk (fun b hx ↦ hb b (ownE_base hx)) (fun b hx ↦ hb b (ownE_ent hx)) h14 h12 (by simp only [c1, c2, c3, c4, Bool.and_self]) c5 c6, h.args.stay s c8, h.few, h13.trans h.r13, hbx.trans h.rbx,
    ⟨s.word c9 (by decide) h.buf.1, s.word c9 (by decide) h.buf.2⟩, h.align⟩

/-- **The columns**: their number, and their rows, two for each of a half. -/
theorem cols_few (he : Entry c) {xb : List (BitVec 64 × Nat)} (h : Ent c r i g q rs xb σ' lines P d sp bytes pv m) : (tab d i).cols.length = ncols c i ∧ 0 < ncols c i ∧ ncols c i < 2 ^ 52 ∧ ∀ t < ncols c i, (colOf c i t).length = 2 * 2 ^ varAt c.a r := by
  have h0 := h.act.turn
  obtain ⟨f1, f2, -⟩ := tab_facts he h0.words.lt.le h0.run h0.lt
  obtain ⟨n0, n1, -, -⟩ := Evals.Entry.inp_sizes he h0.lt
  refine ⟨by rw [f2, List.length_map], n0, n1, fun t ht ↦ ?_⟩
  rw [(col_at he h0.lt ht).2.2.2.2.1, ← f1, h.act.tau, Nat.pow_succ, Nat.mul_comm]

omit [Host] in
/-- The test that the size of `n` vectors of 64 bytes is one of an allocation. -/
theorem size64 {n : Nat} (hn : n < 2 ^ 52) : CmpOp.eq.apply .W8 (BinOp.or.apply .W8
    (BinOp.merge.apply .W8 (BitVec.ofNat 64 9223372036854775776) (if (!CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 9223372036854775776) &&
      !CmpOp.eq.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 9223372036854775776)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.merge.apply .W8 (BitVec.ofNat 64 288230376151711743) (if (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711743) &&
      !CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711743)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true := by
  have a : CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 9223372036854775776) = true := by
    rw [shlE _ (by decide), ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true_eq]
    omega
  have b : CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 288230376151711743) = true := by
    rw [ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true_eq]
    omega
  simp only [a, b, Bool.not_true, Bool.false_and]
  decide

/-- **The buffer of the columns' values.** -/
theorem vals_alloc (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1641 (fun m ↦ Closed c r i g q rs σ' lines P d sp bytes pv m ∧ 2 ^ varAt c.a r < 8) (At k 1833 fun m ↦ ∃ σ'' p, ColAt c r i g q rs p 0 σ'' lines P d sp bytes pv m) := by
  intro m ⟨h, h8⟩
  have H : HomeC c := he.home (by omega)
  have h0 := h.ent.act.turn
  have hk := h0.keptC H
  obtain ⟨en, n0, n1, -⟩ := cols_few he h.ent
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  let n := ncols c i
  let own := ownE c i g q rs [] P d pv
  let vs : List (BitVec 64) := [gotAddr "posix_memalign", BitVec.ofNat 64 n]
  have hrs : valsT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "posix_memalign", 8)] := rfl
  have f704 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1641)⟩) H hrs 704
  have eby : BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6) = BitVec.ofNat 64 (64 * n) := by rw [shlE _ (by decide)]; congr 1; omega
  have w96 : FW c m 96 n := by have := h.args.cols.2; rwa [en] at this
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wVals hrs ⟨got_seen H hk hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rbx.trans f704.symm, trivial⟩ ⟨frame_in H hrs (.ofNat w96), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [(704, 712)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  · exact absurd ((congrArg (!·) (size64 n1)).symm.trans hl1.2.1.1) (by decide)
  · have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (64 * n)) (BitVec.ofNat 64 (64 * n))) (BitVec.ofNat 64 0) = true := by
      rw [← eby]
      exact hl1.2.1.1
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ 64 * n = 0; omega)
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have hdx : (reg st1.data .rdx).toNat = 64 * n := by
    rw [show reg st1.data .rdx = _ from rg (q := .rdx) (v := .bin .shl .W64 (.var 20) (.lit 6)) (by decide +kernel)]
    exact (congrArg BitVec.toNat eby).trans (ofNat_word (by omega))
  have h704 : FW c st1.data 704 0 := tmpl_word H hrs hl1 (o := 704) (v := .lit 0) (by decide +kernel)
  have hbp1 : reg st1.data .rbp = rspOf c.m0 - 8#64 := s1.rbp.trans h0.body.rbp
  have hbx1 : reg st1.data .rbx = tf c.m0 704 := (rg (v := .ptr 0 712) (by decide +kernel)).trans f704
  -- Back from the call.
  have back : ∀ (st2 : MachineState) (σ2 : RtState) (own2 : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (v : BitVec 64), KeptC c (depth c.m0) σ2 lines own2 st2.data → After c.m0 (ownWrites c) ⟨m, Host.addrOf (k + 1641)⟩ st1 "posix_memalign" L own st2 →
      (L = [] ∨ L = [(704, 712)]) → FW c st2.data 704 v.toNat → (∀ b ∈ own, b ∈ own2) → ((reg st2.data .rax).setWidth 32 = 0 → v ≠ 0 ∧ v.toNat % 32 = 0 ∧ (ownE c i g q rs [(v, 64 * n)] P d pv).Perm own2) →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses) →
      Eventually (step1 Host.exe) (fun st ↦ At k 1833 (fun m ↦ ∃ σ'' p, ColAt c r i g q rs p 0 σ'' lines P d sp bytes pv m) st ∨ TableRefused k ⟨m, Host.addrOf (k + 1641)⟩ st) st2 := by
    intro st2 σ2 own2 L v k2 a2 hL x1 ho hv hn2
    have s2 : Stay c [(704, 712)] own st1.data st2.data := (Stay.after a2).more fun r hr ↦ by rcases hL with rfl | rfl <;> [cases hr; exact hr]
    let vs2 : List (BitVec 64) := [0, reg st2.data .rax, v, BitVec.ofNat 64 n, sliceOf c i]
    have hrs2 : valsBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    have f2 := frame_ptr (k := k) (st := st2) H hrs2 704
    have s12 := s1.trans s2 fun _ h ↦ h
    have ha := h.args.stay s12
    refine table_walk H k2 (s2.rbp.trans hbp1) hp wValsBack hrs2 trivial trivial (a2.pc.trans hl1.2.2.2) rfl ⟨rfl, ((a2.regs .rbx rfl).trans hbx1).trans f2.symm, trivial⟩
      ⟨frame_in H hrs2 (.of x1 rfl), frame_in H hrs2 (.ofNat (x := n) (by have := ha.cols.2; rwa [en] at this)), frame_in H hrs2 (.of ha.cols.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, rfl, trivial, trivial, trivial⟩ (Reaches.refl _) ⟨⟨0, [(32, 40), (160, 168)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [(32, 40), (160, 168)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩,
        ⟨8, [(32, 40), (160, 168)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨8, [(32, 40), (160, 168)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    · have e := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at e
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at e
      refine .done _ (.inr (refused_of (memalign_sites 1661 (by decide)) rfl (refused_raw hl3.2.2.1 ?_ (hn2 e)) (hl1.2.2.2 ▸ a2.answered (fun v ↦ v.setWidth 32 ≠ 0) e st3 r3)))
      rw [show reg st3.data .rdi = BitVec.ofNat 64 32 from tmpl_reg hl3 (show wValsBack.S0.reg .rdi = some (.lit 32) by decide +kernel)]
      decide
    · have e := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
      have e' := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 v v) (BitVec.ofNat 64 0) = true at e'
      rw [zero64, decide_eq_true_eq] at e'
      exact absurd e' (hv e).1
    · have e' := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = true at e'
      rw [eq64, decide_eq_true_eq] at e'
      have := congrArg BitVec.toNat e'
      rw [ofNat_word (by omega)] at this
      exact absurd this (by show ¬ n = 0; omega)
    have e := hl3.2.1.2.2.1
    change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
    rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
    obtain ⟨-, hal, hpm⟩ := hv e
    have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have tw := fun {o v} (hx : hasWord valsBackT _ 0 (o + 8) v = true) ↦ tmpl_word H hrs2 hl3 (o := o) (v := v) hx
    have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx : wValsBack.S3.reg q = some (.reg q)) (hx1 : wVals.S2.reg q = some (.reg q)) ↦ ((rg3 hx).trans (a2.regs q hc)).trans (rg hx1)
    have s3' := s3.sub (bs' := own) ho
    have s := s12.trans s3' fun _ h ↦ h
    have hE : Ent c r i g q rs [(v, 64 * n)] σ2 lines P d sp bytes pv st3.data := h.ent.stay he H s (k3.perm hpm) (fun _ hb ↦ ownE_base hb) (fun _ hb ↦ ownE_ent hb) (rr (q := .r14) rfl (by decide +kernel) (by decide +kernel)) (rr (q := .r12) rfl (by decide +kernel) (by decide +kernel))
    have w160 : FW c st3.data 160 n := by
      have := tw (o := 160) (v := .var 22) (by decide +kernel)
      rwa [show (Sym.var 22).eval _ = BitVec.ofNat 64 n from rfl, ofNat_word (by omega)] at this
    exact .done _ (.inl ⟨hl3.2.2, σ2, v, ⟨hE, h.args.stay s, h8, (rr (q := .r13) rfl (by decide +kernel) (by decide +kernel)).trans h.r13, (rg3 (v := .ptr 0 712) (by decide +kernel)).trans f2, ⟨tw (o := 32) (v := .var 21) (by decide +kernel), w160⟩, hal⟩, n0,
      fun t ht ↦ absurd ht (Nat.not_lt_zero _), rg3 (v := .lit 8) (by decide +kernel), rg3 (v := .var 22) (by decide +kernel), rg3 (v := .var 23) (by decide +kernel)⟩)
  refine memalign_step (n := 64 * n) (o := 704) (k := 5) H hpm hSr k1 hl1.2.2.1 ((rg (q := .rdi) (v := .ptr 0 712) (by decide +kernel)).trans f704) (show 704 + 8 ≤ 3840 by decide)
    (by rw [show reg st1.data .rsi = _ from rg (q := .rsi) (v := .lit 32) (by decide +kernel)]; rfl) (by decide) hdx (by omega) r1 (fun st2 σ2 hx hno k2 a2 ↦ ?_) fun st2 σ2 v hx hal hw k2 a2 ↦ ?_
  · have s2 : Stay c [] own st1.data st2.data := .after a2
    exact back st2 σ2 _ _ 0 k2 a2 (.inl rfl) (s2.word (os := [704]) (by decide) (by decide) h704) (fun _ h ↦ h) (fun e ↦ absurd e hx) fun _ ↦ hno
  · exact back st2 σ2 _ _ v k2 a2 (.inr rfl) hw (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ ↦ ⟨(own_live k2 (.head _)).2.2.1, hal, ownE_cons⟩) fun e ↦ absurd hx e

/-- **A column of `n` rows is copied.** -/
private theorem col_turn {n : Nat} {S : SState} (hw : run tableCode ProverX64V3Clmul.Bus.TableSumcheckProve.jumpTargets [1833, 1913] (colT n).i (colT n).S = some [⟨[(colC, true)], S, .at 1833⟩, ⟨[(colC, false)], S, .at 1913⟩]) (hok : colOk n S = true) (hn8 : n ≤ 8) (hn0 : 0 < n)
    (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) (hn : 2 * 2 ^ varAt c.a r = n) : Stretch k 1833 (ColAt c r i g q rs p t σ' lines P d sp bytes pv) fun st ↦
      At k 1833 (ColAt c r i g q rs p (t + 1) σ' lines P d sp bytes pv) st ∨ At k 1913 (ValsDone c r i g q rs p σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.sm.ent.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  obtain ⟨en, n0, n1, hlen⟩ := cols_few he h.sm.ent
  have ht := h.lt
  have hlt := hlen t ht
  rw [hn] at hlt
  obtain ⟨b1, b2, b3, b4, -, b6, b7⟩ := col_at he hi ht
  rw [hlt] at b3 b7
  have hpo : (p, 64 * ncols c i) ∈ ownE c i g q rs [(p, 64 * ncols c i)] P d pv := ownE_more (.head _)
  have hpl := (own_live hk hpo)
  have hpw := hpl.2.1
  unfold NoWrap at hpw
  simp only at hpw
  obtain ⟨v1, v2⟩ := he.ro_seen H hk (List.mem_append_left _ b6) (by simp only; omega)
  obtain ⟨u1, u2⟩ := he.ro_seen H hk (List.mem_append_left _ b7) (by simp only; omega)
  unfold NoWrap at b1
  let A := off (sliceOf c i) (16 * t)
  let Z := off p (64 * t)
  have eA : A.toNat = (sliceOf c i).toNat + 16 * t := toNat_add_ofNat _ _ (by omega)
  have eZ : Z.toNat = p.toNat + 64 * t := toNat_add_ofNat _ _ (by omega)
  have iA : ∀ x, InRange A 16 x → InRange (sliceOf c i) (16 * ncols c i) x := fun x hx ↦ by
    rw [inRange_iff (by rw [eA]; omega), eA] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  have iZ : ∀ x, InRange Z 64 x → InRange p (64 * ncols c i) x := fun x hx ↦ by
    rw [inRange_iff (by rw [eZ]; omega), eZ] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  have s1 : Seen c.S c.m0 m.dmem (A, 16) := v1.part (o := 16 * t) (k := 16) (by simp only; omega) (by decide)
  have s3 : Seen c.S c.m0 m.dmem (Z, 64) := (own_seen H hk hpo).part (o := 64 * t) (k := 64) (by simp only; omega) (by decide)
  have a1 : Apart A 16 Z 64 := ProverAsm.Runtime.Fragment.apart_of_disjoint (by decide) (by decide) s1.noWrap s3.noWrap fun x hx hx' ↦
    not_both_of_apart (he.ro_own H hk (List.mem_append_left _ b6) (by simp only; omega) hpo) v1.noWrap hpl.2.1 (iA x hx) (iZ x hx')
  have a2 : Apart (colP c i t) (8 * n) Z 64 := ProverAsm.Runtime.Fragment.apart_of_disjoint (by omega) (by decide) u1.noWrap s3.noWrap fun x hx hx' ↦
    not_both_of_apart (he.ro_own H hk (List.mem_append_left _ b7) (by simp only; omega) hpo) u1.noWrap hpl.2.1 hx (iZ x hx')
  let vs : List (BitVec 64) := [A, colP c i t, Z, BitVec.ofNat 64 (8 + 16 * t), BitVec.ofNat 64 (ncols c i - t), sliceOf c i, p, 0, 0, 0, 0, valW c i t 0, valW c i t 1, valW c i t 2, valW c i t 3, valW c i t 4, valW c i t 5, valW c i t 6, valW c i t 7]
  have hrs : (colT n).regions (gh c vs) = frameReg c.m0 :: [(A, 16), (colP c i t, 8 * n), (Z, 64)] := rfl
  have hreg : ((colT n).regions (gh c vs))[3]? = some (Z, 64) := rfl
  have hval : ∀ j < 8, (Sym.var (30 + j)).eval ((colT n).envAt k (gh c vs) m) = valW c i t j := fun j hj ↦ by interval_cases j <;> rfl
  have f704 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1833)⟩) H hrs 704
  have o32 : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x ↦ BitVec.add_zero x
  have hwords : AllOf (fun w : Write ↦ ByteWord m.dmem (((colT n).envAt k (gh c vs) m).base w.r + BitVec.ofNat 64 w.off) w.n (w.v.eval ((colT n).envAt k (gh c vs) m))) (colT n).words := allOf_mk fun w hw ↦ by
    have hw : w ∈ [fw 32 (.var 25), ⟨1, 0, 8, .ptr 2 0⟩, ⟨1, 8, 8, .lit n⟩] ++ (List.range n).map fun j ↦ (⟨2, 8 * j, 8, .var (30 + j)⟩ : Write) := hw
    rcases List.mem_append.mp hw with hw | hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact frame_in (k := k) (st := ⟨m, Host.addrOf (k + 1833)⟩) H hrs (.of h.sm.buf.1 rfl)
      · show ByteWord m.dmem (A + BitVec.ofNat 64 0) 8 (colP c i t + BitVec.ofInt 64 0)
        rw [o32, add_ofInt_zero]
        exact .of (wordAt_of_usizeAt (usize_keep b2 ((Same.of_range v2).part _ _ (by simp only; omega)))) rfl
      · show ByteWord m.dmem (A + BitVec.ofNat 64 8) 8 (BitVec.ofNat 64 n)
        rw [show A + BitVec.ofNat 64 8 = off (sliceOf c i) (16 * t + 8) from off_off _ _ _]
        exact .ofNat (wordAt_of_usizeAt (usize_keep b3 ((Same.of_range v2).part _ _ (by simp only; omega))))
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj : j < n := List.mem_range.mp hj
      show ByteWord m.dmem (colP c i t + BitVec.ofNat 64 (8 * j)) 8 ((Sym.var (30 + j)).eval _)
      rw [hval j (by omega)]
      have := ProverAsm.Bus.X64.Table.wAt_wordBytes ((ProverAsm.Commit.X64.Twiddle.KsAt.word b4 (i := j) (by omega)).keep ((Same.of_range u2).part (8 * j) 8 (by simp only; omega)))
      intro u hu
      have := this u hu
      rwa [Nat.zero_add] at this
  simp only [colOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩, o6⟩, o7⟩, o8⟩, o9⟩ := hok
  have key : ∀ (lf : Leaf), lf.S = S → ∀ st1, lf.Holds ((colT n).envAt k (gh c vs) m) k st1 → KeptC c (depth c.m0) σ' lines (ownE c i g q rs [(p, 64 * ncols c i)] P d pv) st1.data →
      (∀ bs : List (BitVec 64 × Nat), (∀ b ∈ bs, b ∈ ownE c i g q rs [(p, 64 * ncols c i)] P d pv ∧ ∀ x, InRange b.1 b.2 x → ¬ InRange Z 64 x) → Stay c [] bs m st1.data) → (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange Z 64 x → st1.data.dmem.get? x = m.dmem.get? x) →
      Sm c r i g q rs p [] σ' lines P d sp bytes pv st1.data ∧ ValsTo c i st1.data.dmem p (t + 1) ∧ reg st1.data .rax = BitVec.ofNat 64 (8 + 16 * (t + 1)) ∧ reg st1.data .rcx = BitVec.ofNat 64 (ncols c i - (t + 1)) ∧ reg st1.data .r15 = sliceOf c i := by
    intro lf e st1 hl k1 s same
    have rg := fun {q v} (hx : S.reg q = some v) ↦ hl.1.regs q v (e ▸ hx)
    have s' := s (ownE c i g q rs [] P d pv) fun b hb ↦ by
      have hb' := (ownE_cons (b := (p, 64 * ncols c i)) (xb := [])).mem_iff.mpr (.tail _ hb)
      refine ⟨hb', fun x hx hx' ↦ ?_⟩
      have e := own_eq hk hb' hpo hx (iZ x hx')
      exact (List.nodup_cons.mp (ownE_cons.nodup_iff.mp (own_nodup hk))).1 (e ▸ hb)
    refine ⟨h.sm.stay he H s' k1 (fun _ h ↦ h) (rg o8) (rg o6) (rg o7) (((rg o5).trans f704).trans h.sm.rbx.symm), fun u hu ↦ ?_, (rg o2).trans ?_, (rg o3).trans ?_, rg o4⟩
    · rcases Nat.lt_or_ge u t with hlt | hge
      · intro l hl
        refine (h.vals u hlt l hl).of_agree fun j hj ↦ ?_
        have e : (off p (64 * u) + BitVec.ofNat 64 (8 * l + j)).toNat = p.toNat + (64 * u + (8 * l + j)) := by rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]; exact toNat_add_ofNat _ _ (by omega)
        refine same _ (hk.own_stk H hpo ((inRange_iff (by simp only; omega)).mpr (by rw [e]; simp only; omega))) fun hx ↦ ?_
        rw [inRange_iff (by rw [eZ]; omega), eZ, e] at hx
        omega
      · obtain rfl : u = t := by omega
        intro l hl'
        have w := ProverAsm.Bus.X64.Table.wAt_of_wordAt (a := Z) (o := 8 * l) (leaf_word hl.1 (e ▸ o1 l hl') hreg)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at w
        have ev : (if l < n then Sym.var (30 + l) else Sym.lit 0).eval ((colT n).envAt k (gh c vs) m) = valW c i u l := by
          split
          · exact hval l hl'
          · rw [valW, List.getD_eq_default _ _ (by omega)]
            rfl
        rw [← ev]
        exact w
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 16) (BitVec.ofNat 64 (8 + 16 * t)) = _
      rw [add64, (natE _ _).2]
      congr 1
      omega
    · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (ncols c i - t)) (BitVec.ofNat 64 1) = _
      rw [sub64]
      have h1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (show ncols c i - t < 2 ^ 64 by omega)]; show 1 ≤ ncols c i - t; omega), ofNat_word (show ncols c i - t < 2 ^ 64 by omega), ofNat_word (show ncols c i - (t + 1) < 2 ^ 64 by omega), h1]
      omega
  have test : ∀ b, (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (ncols c i - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = b → decide (t + 1 < ncols c i) = b := fun b hb ↦ by
    have e : BitVec.ofNat 64 (ncols c i - t) - BitVec.ofNat 64 1 = BitVec.ofNat 64 (ncols c i - t - 1) := by
      have h1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
      apply BitVec.eq_of_toNat_eq
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (show ncols c i - t < 2 ^ 64 by omega)]; show 1 ≤ ncols c i - t; omega), ofNat_word (show ncols c i - t < 2 ^ 64 by omega), ofNat_word (show ncols c i - t - 1 < 2 ^ 64 by omega), h1]
    rw [sub64, e, eq64] at hb
    rw [← hb, ← decide_not, decide_eq_decide]
    refine ⟨fun h1 e ↦ ?_, fun h1 ↦ ?_⟩
    · have := congrArg BitVec.toNat e
      rw [ofNat_word (by omega)] at this
      exact absurd this (by show ¬ ncols c i - t - 1 = 0; omega)
    · by_contra hc
      exact h1 (by rw [show ncols c i - t - 1 = 0 by omega])
  refine held_walk (A := colT n) (vs := vs) (st := ⟨m, _⟩) [(3, 64)] (V := InRange Z 64) (fun x hx ↦ ⟨_, hpo, iZ x hx⟩) H hk h0.body.rbp hp hw hrs ⟨s1, u1, s3, trivial⟩ ⟨⟨.inl (by show (([1, 2] : List Nat).contains 1 && ([1, 2] : List Nat).contains 2) = true; decide), .inr a1, trivial⟩, ⟨.inr a2, trivial⟩, trivial, trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨by decide, fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg)); exact ⟨le_rfl, fun _ h ↦ h⟩⟩) rfl rfl
    ⟨h.rax, h.rcx, h.r15, trivial⟩ hwords trivial ⟨?_, ?_, trivial⟩ (fun _ h ↦ by cases h) (fun x hx ↦ ?_) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], [(3, 0, 64)], depth c.m0, o9, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, ⟨8, [], [(3, 0, 64)], depth c.m0, o9, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, trivial⟩
  · show BinOp.add.apply .W64 (sliceOf c i) (BitVec.ofNat 64 (8 + 16 * t)) = off (sliceOf c i) (16 * t) + BitVec.ofNat 64 8
    rw [add64, off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 8]
  · show BinOp.add.apply .W64 p (BinOp.mul.apply .W64 (BitVec.ofNat 64 (8 + 16 * t)) (BitVec.ofNat 64 4)) = off p (64 * t) + BitVec.ofNat 64 32
    rw [add64, mul64, (natE _ _).1, off, BitVec.add_assoc, ← BitVec.ofNat_add, show (8 + 16 * t) * 4 = 64 * t + 32 by omega]
  · rw [List.mem_singleton.mp hx]
    show ((Z + BitVec.ofInt 64 0) &&& 15#64).toNat < 1
    rw [add_ofInt_zero, BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, eZ]
    have := h.sm.align
    omega
  · obtain ⟨x1, x2, x3, x4, x5⟩ := key _ rfl st1 hl k1 s' same
    exact .done _ (.inl (.inl ⟨hl.2.2, x1, of_decide_eq_true (test true hl.2.1.1), x2, x3, x4, x5⟩))
  · obtain ⟨x1, x2, -⟩ := key _ rfl st1 hl k1 s' same
    have := of_decide_eq_false (test false hl.2.1.1)
    exact .done _ (.inl (.inr ⟨hl.2.2, x1, show t + 1 = ncols c i by omega ▸ x2⟩))

/-- **The loop over the columns.** -/
theorem vals_loop (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : ∀ n t, ncols c i - t = n → Stretch k 1833 (ColAt c r i g q rs p t σ' lines P d sp bytes pv) (At k 1913 (ValsDone c r i g q rs p σ' lines P d sp bytes pv)) := by
  have turn : ∀ t, Stretch k 1833 (ColAt c r i g q rs p t σ' lines P d sp bytes pv) fun st ↦ At k 1833 (ColAt c r i g q rs p (t + 1) σ' lines P d sp bytes pv) st ∨ At k 1913 (ValsDone c r i g q rs p σ' lines P d sp bytes pv) st := fun t m h ↦ by
    have h8 := h.sm.few
    have : varAt c.a r < 3 := by
      by_contra hc
      have : 2 ^ 3 ≤ 2 ^ varAt c.a r := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rcases (by omega : varAt c.a r = 0 ∨ varAt c.a r = 1 ∨ varAt c.a r = 2) with e | e | e
    · exact col_turn (n := 2) wCol2 (by decide +kernel) (by decide) (by decide) he hp hS (by rw [e]; rfl) m h
    · exact col_turn (n := 4) wCol4 (by decide +kernel) (by decide) (by decide) he hp hS (by rw [e]; rfl) m h
    · exact col_turn (n := 8) wCol8 (by decide +kernel) (by decide) (by decide) he hp hS (by rw [e]; rfl) m h
  intro n
  induction n with
  | zero => exact fun t hn m h ↦ absurd h.lt (by omega)
  | succ n ih => exact fun t hn ↦ stretch_bind (turn t) fun st h ↦ h.elim (fun h ↦ .inr ⟨1833, _, h, ih (t + 1) (by omega)⟩) .inl

end

end

#guard_axioms vals_alloc
#guard_axioms vals_loop

end ProverAsm.Bus.X64.Table.Prove.Msg
