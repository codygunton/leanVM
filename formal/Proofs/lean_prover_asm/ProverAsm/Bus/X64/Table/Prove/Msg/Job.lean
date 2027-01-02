module

public import ProverAsm.Bus.X64.Table.Prove.Msg.JobState
import ProverAsm.Bus.X64.Table.Prove.Msg.JobWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.JobWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.GrpsLoop
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Ceil
import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round, eight rows a half or more: the state's buffer and the job's words (1667 to 1795)

- `state_alloc`: the buffer of the state, or a refused allocation. The bound of a `Vec`'s capacity holds.
- `job_words`: the closures, the chunks of both halves, and the count of the tasks, from two divisions.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

public section

section
variable [Host] {c : TCall} {k r i Sr : Nat} {g q v : BitVec 64} {rs : List (BitVec 64)} {xb : List (BitVec 64 × Nat)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

/-- The sizes of the state. -/
theorem Ent.sizes (he : Entry c) (h : Ent c r i g q rs xb σ' lines P d sp bytes pv m) : sideOf c r i d < 2 ^ 54 ∧ widthOf i d < 2 ^ 57 ∧ 0 < widthOf i d ∧ blocksOf c r < 2 ^ 58 ∧ (tab d i).cols.length < 2 ^ 52 ∧ 2 ^ varAt c.a r < 2 ^ 61 := by
  have hr := h.act.turn.words.lt.le
  have hi := h.act.turn.lt
  obtain ⟨a1, a2, a3⟩ := state_size he hr h.act.turn.run hi h.act.tau
  have hh := he.half_lt r
  have hb : blocksOf c r ≤ 2 ^ varAt c.a r := Nat.div_le_self _ _
  refine ⟨a1, a2, a3, by omega, ?_, by omega⟩
  rw [(tab_facts he hr h.act.turn.run hi).2.1, List.length_map]
  exact (Evals.Entry.inp_sizes he hi).2.1

/-- **The state's buffer.** -/
theorem state_alloc (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1667 (fun m ↦ Closed c r i g q rs σ' lines P d sp bytes pv m ∧ 8 ≤ 2 ^ varAt c.a r) (At k 1709 fun m ↦ ∃ σ'' v, StateBuf c r i g q rs v σ'' lines P d sp bytes pv m) := by
  intro m ⟨h, h8⟩
  have H : HomeC c := he.home (by omega)
  have h0 := h.ent.act.turn
  have hk := h0.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.ent.sizes he
  have hb0 : 0 < blocksOf c r := Nat.div_pos h8 (by decide)
  have hs0 : 0 < sideOf c r i d := Nat.mul_pos hb0 z3
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  let own := ownE c i g q rs [] P d pv
  let vs : List (BitVec 64) := [gotAddr "posix_memalign", BitVec.ofNat 64 (2 ^ varAt c.a r), BitVec.ofNat 64 (widthOf i d), off (recOf P i) 56, BitVec.ofNat 64 (tab d i).cols.length]
  have hrs : stateT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "posix_memalign", 8)] := rfl
  have f704 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1667)⟩) H hrs 704
  have ebl : BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (blocksOf c r) := by
    rw [shr64 _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, ofNat_word (by omega), ofNat_word (by omega), Nat.shiftRight_eq_div_pow]
  have esd : BinOp.mul.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 (widthOf i d)) = BitVec.ofNat 64 (sideOf c r i d) := by rw [ebl, mul64, (natE _ _).1]
  have edb : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 (widthOf i d)))
      (BinOp.mul.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 (widthOf i d))) = BitVec.ofNat 64 (2 * sideOf c r i d) := by
    rw [esd, add64, (natE _ _).2, Nat.two_mul]
  have eby : BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BinOp.mul.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 (widthOf i d))) (BitVec.ofNat 64 7))
      (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BinOp.mul.apply .W64 (BinOp.shr.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 (widthOf i d))) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 2)) =
        BitVec.ofNat 64 (384 * sideOf c r i d) := by
    rw [esd, shlE _ (by decide), mul64, (natE _ _).1, add64, (natE _ _).2]
    congr 1
    omega
  let L1 : List (Nat × Nat) := [(1720, 1728), (1016, 1024), (1152, 1216), (432, 440), (704, 712)]
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wState hrs ⟨got_seen H hk hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rax, h.rdi, h.r13, h.rbx.trans f704.symm, trivial⟩ ⟨frame_in H hrs (.ofNat h.args.cols.2), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun _ h ↦ by cases h) (bs := [(1184, 32), (1152, 32)]) rfl (by decide) ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, L1, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  · have ec : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (2 * sideOf c r i d)) (BitVec.ofNat 64 48038396025285290) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 (2 * sideOf c r i d)) (BitVec.ofNat 64 48038396025285290)) = true := by
      rw [← edb]
      exact hl1.2.1.1
    rw [ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true (by omega), Bool.not_true, Bool.false_and] at ec
    cases ec
  · have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (384 * sideOf c r i d)) (BitVec.ofNat 64 (384 * sideOf c r i d))) (BitVec.ofNat 64 0) = true := by
      rw [← eby]
      exact hl1.2.1.1
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ 384 * sideOf c r i d = 0; omega)
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have hdx : (reg st1.data .rdx).toNat = 384 * sideOf c r i d := by
    rw [show reg st1.data .rdx = _ from rg (q := .rdx) (v := .bin .add .W64 (.bin .shl .W64 (.bin .mul .W64 (.bin .shr .W64 (.var 20) (.lit 3)) (.var 21)) (.lit 7)) (.bin .mul .W64 (.bin .shl .W64 (.bin .mul .W64 (.bin .shr .W64 (.var 20) (.lit 3)) (.var 21)) (.lit 7)) (.lit 2)))
      (by decide +kernel)]
    exact (congrArg BitVec.toNat eby).trans (ofNat_word (by omega))
  have ws : WordsIn c (bufWs c r i d) st1.data := words_in (ss := [(432, .bin .add .W64 (.bin .mul .W64 (.bin .shr .W64 (.var 20) (.lit 3)) (.var 21)) (.bin .mul .W64 (.bin .shr .W64 (.var 20) (.lit 3)) (.var 21))), (1720, .bin .shr .W64 (.var 20) (.lit 3)),
      (1016, .var 23), (1152, .lit 0), (1160, .lit 0), (1168, .lit 0), (1176, .lit 0), (1184, .lit 0), (1192, .lit 0), (1200, .lit 0), (1208, .lit 0)]) H hrs hl1 (by decide +kernel)
    ⟨rfl, edb, rfl, ebl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have h704 : FW c st1.data 704 0 := tmpl_word H hrs hl1 (o := 704) (v := .lit 0) (by decide +kernel)
  have hbp1 : reg st1.data .rbp = rspOf c.m0 - 8#64 := s1.rbp.trans h0.body.rbp
  have hbx1 : reg st1.data .rbx = tf c.m0 704 := (rg (v := .ptr 0 712) (by decide +kernel)).trans f704
  have h131 : reg st1.data .r13 = off (recOf P i) 56 := rg (v := .var 22) (by decide +kernel)
  -- Back from the call.
  have back : ∀ (st2 : MachineState) (σ2 : RtState) (own2 : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (v : BitVec 64), KeptC c (depth c.m0) σ2 lines own2 st2.data → After c.m0 (ownWrites c) ⟨m, Host.addrOf (k + 1667)⟩ st1 "posix_memalign" L own st2 →
      (L = [] ∨ L = [(704, 712)]) → FW c st2.data 704 v.toNat → (∀ b ∈ own, b ∈ own2) → ((reg st2.data .rax).setWidth 32 = 0 → v ≠ 0 ∧ v.toNat % 64 = 0 ∧ (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv).Perm own2) →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses) →
      Eventually (step1 Host.exe) (fun st ↦ At k 1709 (fun m ↦ ∃ σ'' v, StateBuf c r i g q rs v σ'' lines P d sp bytes pv m) st ∨ TableRefused k ⟨m, Host.addrOf (k + 1667)⟩ st) st2 := by
    intro st2 σ2 own2 L v k2 a2 hL x1 ho hv hn2
    have s2 : Stay c [(704, 712)] own st1.data st2.data := (Stay.after a2).more fun r hr ↦ by rcases hL with rfl | rfl <;> [cases hr; exact hr]
    let vs2 : List (BitVec 64) := [0, reg st2.data .rax, v, BitVec.ofNat 64 (2 * sideOf c r i d), BitVec.ofNat 64 (blocksOf c r), BitVec.ofNat 64 (widthOf i d), off (recOf P i) 56]
    have hrs2 : stateBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    have f2 := frame_ptr (k := k) (st := st2) H hrs2 704
    have ws2 := ws.stay (os := bufOs) s2 (by decide) rfl
    have s12 := s1.trans s2 fun _ h ↦ h
    have hwd := (h.ent.clo.stay s12).width
    refine table_walk H k2 (s2.rbp.trans hbp1) hp wStateBack hrs2 trivial trivial (a2.pc.trans hl1.2.2.2) rfl ⟨rfl, ((a2.regs .rbx rfl).trans hbx1).trans f2.symm, (a2.regs .r13 rfl).trans h131, trivial⟩
      ⟨frame_in H hrs2 (.of x1 rfl), frame_in H hrs2 (.of ws2.1 rfl), frame_in H hrs2 (.of ws2.2.1 rfl), frame_in H hrs2 (.ofNat hwd), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, rfl, trivial, trivial⟩ (Reaches.refl _) ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩,
        ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    · have e := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at e
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at e
      refine .done _ (.inr (refused_of (memalign_sites 1690 (by decide)) rfl (refused_raw hl3.2.2.1 ?_ (hn2 e)) (hl1.2.2.2 ▸ a2.answered (fun v ↦ v.setWidth 32 ≠ 0) e st3 r3)))
      rw [show reg st3.data .rdi = BitVec.ofNat 64 64 from tmpl_reg hl3 (show wStateBack.S0.reg .rdi = some (.lit 64) by decide +kernel)]
      decide
    all_goals
      have e := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
      obtain ⟨hv0, hal, hpm⟩ := hv e
    · have e' := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 v v) (BitVec.ofNat 64 0) = true at e'
      rw [zero64, decide_eq_true_eq] at e'
      exact absurd e' hv0
    have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx : wStateBack.S2.reg q = some (.reg q)) (hx1 : wState.S2.reg q = some (.reg q)) ↦ ((rg3 hx).trans (a2.regs q hc)).trans (rg hx1)
    have s3' := s3.sub (bs' := own) ho
    have s := s12.trans s3' fun _ h ↦ h
    have hE : Ent c r i g q rs [(v, 384 * sideOf c r i d)] σ2 lines P d sp bytes pv st3.data := h.ent.stay he H s (k3.perm hpm) (fun _ hb ↦ ownE_base hb) (fun _ hb ↦ ownE_ent hb) (rr (q := .r14) rfl (by decide +kernel) (by decide +kernel)) (rr (q := .r12) rfl (by decide +kernel) (by decide +kernel))
    have ha := h.args.stay s
    exact .done _ (.inl ⟨hl3.2.2, σ2, v, ⟨hE, ha.half, hb0, hal, ws2.stay (os := bufOs) s3' (by decide) rfl⟩, ha, rg3 (v := .var 23) (by decide +kernel), rg3 (v := .var 24) (by decide +kernel), rg3 (v := .var 22) (by decide +kernel), rg3 (v := .var 21) (by decide +kernel),
      rg3 (v := .var 25) (by decide +kernel), (rg3 (v := .ptr 0 712) (by decide +kernel)).trans f2⟩)
  refine memalign_step (n := 384 * sideOf c r i d) (o := 704) (k := 6) H hpm hSr k1 hl1.2.2.1 ((rg (q := .rdi) (v := .ptr 0 712) (by decide +kernel)).trans f704) (show 704 + 8 ≤ 3840 by decide)
    (by rw [show reg st1.data .rsi = _ from rg (q := .rsi) (v := .lit 64) (by decide +kernel)]; rfl) (by decide) hdx (by omega) r1 (fun st2 σ2 hx hno k2 a2 ↦ ?_) fun st2 σ2 v hx hal hw k2 a2 ↦ ?_
  · have s2 : Stay c [] own st1.data st2.data := .after a2
    exact back st2 σ2 _ _ 0 k2 a2 (.inl rfl) (s2.word (os := [704]) (by decide) (by decide) h704) (fun _ h ↦ h) (fun e ↦ absurd e hx) fun _ ↦ hno
  · exact back st2 σ2 _ _ v k2 a2 (.inr rfl) hw (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ ↦ ⟨(own_live k2 (.head _)).2.2.1, hal, ownE_cons⟩) fun e ↦ absurd hx e

omit [Host] in
theorem divs_at : (tableCode[1749]? = some (divDir .W64 .rdi) ∧ tableCode[1765]? = some (divDir .W64 .rdi)) ∧ tableCode[1754]? = some (divDir .W32 .rdi) ∧ tableCode[1770]? = some (divDir .W32 .rdi) := by decide +kernel

/-- **What both divisions have in common**: the job's words so far, with RSI `si`. -/
structure Around (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (w : Width) (si : BitVec 64) (m : MachineData) : Prop where
  buf : Buf c r i g q rs v [] σ' lines P d sp bytes pv m
  args : Args c r i P d m
  clo : WordsIn c (cloWs c r i P d v) m
  rcx : reg m .rcx = BitVec.ofNat 64 (sideOf c r i d)
  rdi : reg m .rdi = BitVec.ofNat 64 (16 * widthOf i d)
  r8 : reg m .r8 = v
  rbx : reg m .rbx = tf c.m0 704
  rsi : reg m .rsi = si
  fits : sideOf c r i d < 2 ^ w.bits ∧ 16 * widthOf i d < 2 ^ w.bits

/-- **At a division.** -/
structure PreDiv (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (w : Width) (si : BitVec 64) (m : MachineData) : Prop extends Around c r i g q rs v σ' lines P d sp bytes pv w si m where
  rdx : reg m .rdx = BitVec.ofNat 64 0
  rax : NativeRustcX64.Sym.low w (reg m .rax) = NativeRustcX64.Sym.low w (BitVec.ofNat 64 (sideOf c r i d))

/-- **After it.** -/
structure PostDiv (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (w : Width) (si : BitVec 64) (m : MachineData) : Prop extends Around c r i g q rs v σ' lines P d sp bytes pv w si m where
  rax : reg m .rax = BitVec.ofNat 64 (sideOf c r i d / (16 * widthOf i d))
  rdx : reg m .rdx = BitVec.ofNat 64 (sideOf c r i d % (16 * widthOf i d))

/-- **A division.** -/
theorem div_st (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {w : Width} (hw : w = .W32 ∨ w = .W64) {j : Nat} (hj : tableCode[j]? = some (divDir w .rdi)) {si : BitVec 64} :
    Stretch k j (PreDiv c r i g q rs v σ' lines P d sp bytes pv w si) (At k (j + 1) (PostDiv c r i g q rs v σ' lines P d sp bytes pv w si)) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.buf.ent.act.turn.keptC H
  have hz := h.buf.ent.sizes he
  refine (div_to hw (placed_infix hp hj) h.rdx h.rax h.rdi h.fits.1 h.fits.2 (Nat.mul_pos (by decide) hz.2.2.1)).mono fun st ⟨a1, a2, a3, a4, a5, a6⟩ ↦ .inl ⟨a1, ?_⟩
  have sm : ∀ q, st.data.dmem.get? q = m.dmem.get? q := fun q ↦ by rw [a4]
  have rr := fun q h1 h2 ↦ a6 q h1 h2
  have k1 : KeptC c (depth c.m0) σ' lines (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv) st.data := hk.congr H (by omega) ((rr .rsp (by decide) (by decide)).trans hk.rsp) a5 sm
  have s : Stay c [] (ownE c i g q rs [] P d pv) m st.data := ⟨rr .rbp (by decide) (by decide), fun _ _ _ ↦ sm _, fun _ _ _ _ ↦ sm _, fun _ _ ↦ sm _⟩
  exact ⟨⟨h.buf.stay he H s k1 (fun _ h ↦ h) (rr _ (by decide) (by decide)) (rr _ (by decide) (by decide)), h.args.stay s, h.clo.stay (os := cloOs) s (by decide) rfl, (rr _ (by decide) (by decide)).trans h.rcx, (rr _ (by decide) (by decide)).trans h.rdi,
    (rr _ (by decide) (by decide)).trans h.r8, (rr _ (by decide) (by decide)).trans h.rbx, (rr _ (by decide) (by decide)).trans h.rsi, h.fits⟩, a2, a3⟩

/-- **The words before the first division** (1709). Both checks of the chunks hold. -/
theorem job_head (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1709 (StateBuf c r i g q rs v σ' lines P d sp bytes pv) fun st ↦
    (∃ si, At k 1749 (PreDiv c r i g q rs v σ' lines P d sp bytes pv .W64 si) st) ∨ ∃ si, At k 1754 (PreDiv c r i g q rs v σ' lines P d sp bytes pv .W32 si) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.buf.ent.act.turn.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.buf.ent.sizes he
  have hsz : d.eqr.size < 2 ^ 64 := by rw [← h.buf.ent.act.turn.eqr.1.2]; exact wordOf_lt_pow _ _ 8
  let vs : List (BitVec 64) := [0, BitVec.ofNat 64 (blocksOf c r), BitVec.ofNat 64 (widthOf i d), BitVec.ofNat 64 (2 * sideOf c r i d), v, off (recOf P i) 56, (c.a.bufs.getD i default).slice, BitVec.ofNat 64 (tab d i).cols.length, P.eqr.1, BitVec.ofNat 64 d.eqr.size]
  have hrs : jobT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have fp := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1709)⟩) H hrs
  have esd : BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocksOf c r)) (BitVec.ofNat 64 (widthOf i d)) = BitVec.ofNat 64 (sideOf c r i d) := by rw [mul64, (natE _ _).1]
  have ech : BinOp.shl.apply .W64 (BitVec.ofNat 64 (widthOf i d)) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * widthOf i d) := by rw [shlE _ (by decide), Nat.mul_comm]; rfl
  have esu : BinOp.sub.apply .W64 (BitVec.ofNat 64 (2 * sideOf c r i d)) (BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocksOf c r)) (BitVec.ofNat 64 (widthOf i d))) = BitVec.ofNat 64 (sideOf c r i d) := by
    rw [esd, sub64, subE (by omega)]
    congr 1
    omega
  have eof : BinOp.add.apply .W64 v (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocksOf c r)) (BitVec.ofNat 64 (widthOf i d)))
      (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocksOf c r)) (BitVec.ofNat 64 (widthOf i d))) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 6)) = off v (192 * sideOf c r i d) := by
    rw [esd, mul64, (natE _ _).1, add64 (BitVec.ofNat 64 _), (natE _ _).2, shlE _ (by decide), add64, off]
    refine congrArg (v + BitVec.ofNat 64 ·) ?_
    omega
  have c32 := both32 (a := sideOf c r i d) (b := 16 * widthOf i d) (by omega) (by omega)
  let L1 : List (Nat × Nat) := [(704, 784), (1536, 1584)]
  refine table_walk (st := ⟨m, _⟩) H hk h.buf.ent.act.turn.body.rbp hp wJob hrs trivial trivial rfl rfl ⟨h.rax, h.rdi, h.rdx, h.r8, h.r13, h.rbx.trans (fp 704).symm, trivial⟩
    ⟨frame_in H hrs (.of h.args.cols.1 rfl), frame_in H hrs (.ofNat h.args.cols.2), frame_in H hrs (.of h.args.weights.1 rfl), frame_in H hrs (.ofNat h.args.weights.2), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [(704, 784)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩,
      ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  -- Both halves lie in the state.
  · have ec : CmpOp.ult.apply .W64 (BitVec.ofNat 64 (2 * sideOf c r i d)) (BitVec.ofNat 64 (sideOf c r i d)) = true := by
      rw [← esd]
      exact hl1.2.1.1
    rw [ult64, ofNat_word (by omega), ofNat_word (by omega), decide_eq_true_eq] at ec
    omega
  -- A chunk is not empty.
  · have ec : CmpOp.eq.apply .W64 (BitVec.ofNat 64 (16 * widthOf i d)) (BitVec.ofNat 64 0) = true := by
      rw [← ech]
      exact hl1.2.1.1
    rw [eq64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ 16 * widthOf i d = 0; omega)
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have ec := hl1.2.1.1
    have e2 : ∀ b, CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 (blocksOf c r)) (BitVec.ofNat 64 (widthOf i d))) (BinOp.shl.apply .W64 (BitVec.ofNat 64 (widthOf i d)) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 32))
        (BitVec.ofNat 64 0) = b → decide (sideOf c r i d < 2 ^ 32 ∧ 16 * widthOf i d < 2 ^ 32) = b := fun b hb ↦ by rwa [esd, ech, c32] at hb
    have ws : WordsIn c (cloWs c r i P d v) st1.data := words_in (ss := [(704, .ptr 0 1728), (712, .var 24), (720, .ptr 0 1024), (728, .var 25), (736, .var 26), (744, .ptr 0 1016), (752, .ptr 0 1312), (760, .ptr 0 1496), (768, .var 27), (776, .var 28), (1536, .var 23),
        (1544, .bin .shl .W64 (.var 21) (.lit 4)), (1552, .bin .mul .W64 (.var 20) (.var 21)), (1560, .bin .add .W64 (.var 23) (.bin .shl .W64 (.bin .add .W64 (.bin .mul .W64 (.var 20) (.var 21)) (.bin .mul .W64 (.bin .mul .W64 (.var 20) (.var 21)) (.lit 2))) (.lit 6))),
        (1568, .bin .shl .W64 (.var 21) (.lit 4)), (1576, .bin .sub .W64 (.var 22) (.bin .mul .W64 (.var 20) (.var 21)))]) H hrs hl1 (by decide +kernel)
      ⟨rfl, fp 1720, rfl, rfl, rfl, fp 1016, rfl, rfl, rfl, rfl, rfl, fp 1008, rfl, fp 1304, rfl, fp 1488, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ech, rfl, esd, rfl, eof, rfl, ech, rfl, esu, trivial⟩
    have hA : ∀ w : Width, (sideOf c r i d < 2 ^ w.bits ∧ 16 * widthOf i d < 2 ^ w.bits) → PreDiv c r i g q rs v σ' lines P d sp bytes pv w (reg st1.data .rsi) st1.data := fun w hf ↦
      ⟨⟨h.buf.stay he H (s1.sub fun _ hb ↦ (ownE_cons.mem_iff.mpr (.tail _ hb))) k1 (fun _ h ↦ h) (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)), h.args.stay s1, ws,
        (rg (v := .bin .sub .W64 (.var 22) (.bin .mul .W64 (.var 20) (.var 21))) (by decide +kernel)).trans esu, (rg (v := .bin .shl .W64 (.var 21) (.lit 4)) (by decide +kernel)).trans ech, rg (v := .var 23) (by decide +kernel), (rg (v := .ptr 0 712) (by decide +kernel)).trans (fp 704), rfl, hf⟩,
        rg (v := .lit 0) (by decide +kernel), congrArg _ ((rg (v := .bin .mul .W64 (.var 20) (.var 21)) (by decide +kernel)).trans esd)⟩
  · exact .done _ (.inl (.inr ⟨_, hl1.2.2, hA .W32 (of_decide_eq_true (e2 true ec))⟩))
  · exact .done _ (.inl (.inl ⟨_, hl1.2.2, hA .W64 ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩⟩))

/-- The count of the tasks, as the code computes it from a quotient and a remainder. -/
def ceilE (x : Sym) : Sym := .bin .sub .W64 (.bin .sub .W64 x (.lit 18446744073709551615)) (.ite (.cmp .ult .W64 (.var 21) (.lit 1)) (.lit 1) (.lit 0))

/-- **Between the divisions.** -/
theorem div_one (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {si : BitVec 64} {w : Width} {j : Nat} (hj : w = .W64 ∧ j = 1750 ∨ w = .W32 ∧ j = 1755) :
    Stretch k j (PostDiv c r i g q rs v σ' lines P d sp bytes pv w si) fun st ↦
      At k 1765 (PreDiv c r i g q rs v σ' lines P d sp bytes pv .W64 (BitVec.ofNat 64 (tasksN c r))) st ∨ At k 1770 (PreDiv c r i g q rs v σ' lines P d sp bytes pv .W32 (BitVec.ofNat 64 (tasksN c r))) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.buf.ent.act.turn.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.buf.ent.sizes he
  obtain ⟨t1, t2⟩ := topo_seen H hk
  have hce := ceil_eval (b := blocksOf c r) (n := 16) (w := widthOf i d) (by decide) z4 z3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (show sideOf c r i d < _ by omega))
  have hdl : sideOf c r i d / (16 * widthOf i d) ≤ sideOf c r i d := Nat.div_le_self _ _
  let vs : List (BitVec 64) := [0, BitVec.ofNat 64 (sideOf c r i d / (16 * widthOf i d)), BitVec.ofNat 64 (sideOf c r i d % (16 * widthOf i d)), BitVec.ofNat 64 (sideOf c r i d), BitVec.ofNat 64 (16 * widthOf i d), v, si, addrOf topologyLabel]
  have hrs : ∀ n, (divT n).regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20)] := fun _ ↦ rfl
  have f704 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + j)⟩) H (hrs j) 704
  have trunc : NativeRustcX64.Sym.low .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 (sideOf c r i d))) = NativeRustcX64.Sym.low .W32 (BitVec.ofNat 64 (sideOf c r i d)) := by simp [UnOp.apply, NativeRustcX64.Sym.low, ext, Width.bits]
  have c32 := both32 (a := sideOf c r i d) (b := 16 * widthOf i d) (by omega) (by omega)
  have fin : ∀ (S : SState) (st1 : MachineState) (w' : Width), Match ((divT j).envAt k (gh c vs) m) S st1.data → (S.reg .rcx = some (.var 22) ∧ S.reg .rdi = some (.var 23) ∧ S.reg .r8 = some (.var 24) ∧ S.reg .rbx = some (.ptr 0 712) ∧ S.reg .rdx = some (.lit 0) ∧
      S.reg .r14 = some (.reg .r14) ∧ S.reg .r12 = some (.reg .r12)) → reg st1.data .rsi = BitVec.ofNat 64 (tasksN c r) → NativeRustcX64.Sym.low w' (reg st1.data .rax) = NativeRustcX64.Sym.low w' (BitVec.ofNat 64 (sideOf c r i d)) →
      (sideOf c r i d < 2 ^ w'.bits ∧ 16 * widthOf i d < 2 ^ w'.bits) → KeptC c (depth c.m0) σ' lines (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv) st1.data → Stay c [] (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv) m st1.data →
      PreDiv c r i g q rs v σ' lines P d sp bytes pv w' (BitVec.ofNat 64 (tasksN c r)) st1.data := by
    intro S st1 w' hM ⟨a1, a2, a3, a4, a5, a6, a7⟩ hsi hax hf k1 s1
    exact ⟨⟨h.buf.stay he H (s1.sub fun _ hb ↦ (ownE_cons.mem_iff.mpr (.tail _ hb))) k1 (fun _ h ↦ h) (hM.regs .r14 (.reg .r14) a6) (hM.regs .r12 (.reg .r12) a7), h.args.stay s1, h.clo.stay (os := cloOs) s1 (by decide) rfl, hM.regs .rcx (.var 22) a1, hM.regs .rdi (.var 23) a2,
      hM.regs .r8 (.var 24) a3, (hM.regs .rbx (.ptr 0 712) a4).trans f704, hsi, hf⟩, hM.regs .rdx (.lit 0) a5, hax⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine table_walk (A := divT 1750) (st := ⟨m, _⟩) H hk h.buf.ent.act.turn.body.rbp hp wDiv1 (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rax, h.rdx, h.rcx, h.rdi, h.r8, h.rsi, h.rbx.trans f704.symm, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
    · have ec := hl.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.shr.apply .W64 (BinOp.or.apply .W64 (BitVec.ofNat 64 _) (BitVec.ofNat 64 _)) (BitVec.ofNat 64 32)) (BitVec.ofNat 64 0) = true at ec
      rw [c32, decide_eq_true_eq] at ec
      refine .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ((hl.1.regs .rsi (ceilE (.var 20)) (by decide +kernel)).trans hce) ?_ ec k1 s1⟩))
      rw [show reg st1.data .rax = _ from hl.1.regs .rax (.un .trunc .W32 (.var 22)) (by decide +kernel)]
      exact trunc
    · exact .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ((hl.1.regs .rsi (ceilE (.var 20)) (by decide +kernel)).trans hce) (congrArg _ (hl.1.regs .rax (.var 22) (by decide +kernel))) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))
  · have ht := trunc32 (Nat.lt_of_le_of_lt hdl h.fits.1)
    have hsi : (ceilE (.un .trunc .W32 (.var 20))).eval ((divT 1755).envAt k (gh c vs) m) = BitVec.ofNat 64 (tasksN c r) := by
      refine Eq.trans ?_ hce
      show BinOp.sub.apply .W64 (BinOp.sub.apply .W64 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 _)) _) _ = _
      rw [ht]
      rfl
    refine table_walk (A := divT 1755) (st := ⟨m, _⟩) H hk h.buf.ent.act.turn.body.rbp hp wDiv1s (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rax, h.rdx, h.rcx, h.rdi, h.r8, h.rsi, h.rbx.trans f704.symm, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ ?_⟩, trivial⟩
    · refine .done _ (.inl (.inr ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ((hl.1.regs .rsi _ (by decide +kernel)).trans hsi) ?_ h.fits k1 s1⟩))
      rw [show reg st1.data .rax = _ from hl.1.regs .rax (.un .trunc .W32 (.var 22)) (by decide +kernel)]
      exact trunc
    · exact .done _ (.inl (.inl ⟨hl.2.2, fin _ st1 _ hl.1 (by decide +kernel) ((hl.1.regs .rsi _ (by decide +kernel)).trans hsi) (congrArg _ (hl.1.regs .rax (.var 22) (by decide +kernel))) ⟨by show _ < 2 ^ 64; omega, by show _ < 2 ^ 64; omega⟩ k1 s1⟩))

/-- The symbols of `runWs` after the last division, the quotient in `x`. -/
def runS (x : Sym) : List (Nat × Sym) :=
  [(528, .var 24), (1792, .ptr 0 1160), (1800, .ptr 0 1024), (1808, .ptr 0 712), (1816, .ptr 0 1544), (976, .ptr 0 1800), (984, .ptr 0 39), (992, .ptr 0 1816), (32, maxE (ceilE x) 25)]

/-- **After the last division** (1766, 1771). -/
theorem div_last (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {w : Width} {j : Nat} (hj : w = .W64 ∧ j = 1766 ∨ w = .W32 ∧ j = 1771) :
    Stretch k j (PostDiv c r i g q rs v σ' lines P d sp bytes pv w (BitVec.ofNat 64 (tasksN c r))) (At k 1795 fun m ↦ JobW c r i g q rs v [] σ' lines P d sp bytes pv m ∧ Args c r i P d m) := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.buf.ent.act.turn.keptC H
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := h.buf.ent.sizes he
  obtain ⟨t1, t2⟩ := topo_seen H hk
  have hce := ceil_eval (b := blocksOf c r) (n := 16) (w := widthOf i d) (by decide) z4 z3 (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mod_le _ _)) (show sideOf c r i d < _ by omega))
  have hdl : sideOf c r i d / (16 * widthOf i d) ≤ sideOf c r i d := Nat.div_le_self _ _
  let vs : List (BitVec 64) := [0, BitVec.ofNat 64 (sideOf c r i d / (16 * widthOf i d)), BitVec.ofNat 64 (sideOf c r i d % (16 * widthOf i d)), BitVec.ofNat 64 (sideOf c r i d), BitVec.ofNat 64 (16 * widthOf i d), v, BitVec.ofNat 64 (tasksN c r), addrOf topologyLabel]
  have hrs : ∀ n, (divT n).regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20)] := fun _ ↦ rfl
  have fp := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + j)⟩) H (hrs j)
  let L1 : List (Nat × Nat) := [(528, 536), (32, 40), (1792, 1824), (976, 1000)]
  have fin : ∀ (lf : Leaf) (st1 : MachineState) (x : Sym), lf.Holds ((divT j).envAt k (gh c vs) m) k st1 → (lf.S.reg .r14 = some (.reg .r14) ∧ lf.S.reg .r12 = some (.reg .r12)) → ((runS x).all fun p ↦ hasWord (divT j) lf.S 0 (p.1 + 8) p.2) = true →
      (ceilE x).eval ((divT j).envAt k (gh c vs) m) = BitVec.ofNat 64 (tasksN c r) → KeptC c (depth c.m0) σ' lines (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv) st1.data → Stay c L1 (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv) m st1.data →
      JobW c r i g q rs v [] σ' lines P d sp bytes pv st1.data ∧ Args c r i P d st1.data := by
    intro lf st1 x hl ⟨a6, a7⟩ hw hx k1 s1
    exact ⟨⟨h.buf.stay he H (s1.sub fun _ hb ↦ (ownE_cons.mem_iff.mpr (.tail _ hb))) k1 (fun _ h ↦ h) (hl.1.regs .r14 (.reg .r14) a6) (hl.1.regs .r12 (.reg .r12) a7), h.clo.stay (os := cloOs) s1 (by decide) rfl,
      words_in (st := ⟨m, Host.addrOf (k + j)⟩) H (hrs j) hl hw ⟨rfl, rfl, rfl, fp 1152, rfl, fp 1016, rfl, fp 704, rfl, fp 1536, rfl, fp 1792, rfl, fp 31, rfl, fp 1808, rfl, max_eval rfl hx, trivial⟩⟩, h.args.stay s1⟩
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact table_walk (A := divT 1766) (st := ⟨m, _⟩) H hk h.buf.ent.act.turn.body.rbp hp wDiv2 (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rax, h.rdx, h.rcx, h.rdi, h.r8, h.rsi, h.rbx.trans (fp 704).symm, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl ⟨hl.2.2, fin _ st1 (.var 20) hl (by decide +kernel) (by decide +kernel) hce k1 s1⟩)⟩, trivial⟩
  · exact table_walk (A := divT 1771) (st := ⟨m, _⟩) H hk h.buf.ent.act.turn.body.rbp hp wDiv2s (hrs _) ⟨t1, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.rax, h.rdx, h.rcx, h.rdi, h.r8, h.rsi, h.rbx.trans (fp 704).symm, trivial⟩ ⟨t2, trivial⟩ ⟨rfl, trivial⟩ trivial
      (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl _ k1 s1 ↦ .done _ (.inl ⟨hl.2.2, fin _ st1 (.var 20) hl (by decide +kernel) (by decide +kernel) hce k1 s1⟩)⟩, trivial⟩

/-- **The job's words** (1667 to 1795). -/
theorem job_words (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1667 (fun m ↦ Closed c r i g q rs σ' lines P d sp bytes pv m ∧ 8 ≤ 2 ^ varAt c.a r) (At k 1795 fun m ↦ ∃ σ'' v, JobW c r i g q rs v [] σ'' lines P d sp bytes pv m ∧ Args c r i P d m) := by
  have hS : 3952 ≤ c.S := by omega
  have last : ∀ {σ2 v w j}, (w = .W64 ∧ j = 1765 ∨ w = .W32 ∧ j = 1770) → Stretch k j (PreDiv c r i g q rs v σ2 lines P d sp bytes pv w (BitVec.ofNat 64 (tasksN c r)))
      (At k 1795 fun m ↦ ∃ σ'' v, JobW c r i g q rs v [] σ'' lines P d sp bytes pv m ∧ Args c r i P d m) := fun {σ2 v w j} hj ↦
    stretch_bind (div_st he hp hS (hj.symm.imp And.left And.left) (by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact divs_at.1.2; exact divs_at.2.2])) fun st h ↦
      .inr ⟨j + 1, _, h, stretch_bind (div_last he hp hS (hj.imp (And.imp_right (congrArg (· + 1))) (And.imp_right (congrArg (· + 1))))) fun _ h ↦ .inl ⟨h.1, σ2, v, h.2⟩⟩
  have first : ∀ {σ2 v si w j}, (w = .W64 ∧ j = 1749 ∨ w = .W32 ∧ j = 1754) → Stretch k j (PreDiv c r i g q rs v σ2 lines P d sp bytes pv w si)
      (At k 1795 fun m ↦ ∃ σ'' v, JobW c r i g q rs v [] σ'' lines P d sp bytes pv m ∧ Args c r i P d m) := fun {σ2 v si w j} hj ↦
    stretch_bind (div_st he hp hS (hj.symm.imp And.left And.left) (by rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact divs_at.1.1; exact divs_at.2.1])) fun st h ↦
      .inr ⟨j + 1, _, h, stretch_bind (div_one he hp hS (hj.imp (And.imp_right (congrArg (· + 1))) (And.imp_right (congrArg (· + 1))))) fun _ h ↦
        h.elim (fun h ↦ .inr ⟨_, _, h, last (.inl ⟨rfl, rfl⟩)⟩) fun h ↦ .inr ⟨_, _, h, last (.inr ⟨rfl, rfl⟩)⟩⟩
  refine stretch_bind (state_alloc he hp hpm hSr) fun st ⟨hpc, σ2, v, h⟩ ↦ .inr ⟨1709, _, ⟨hpc, h⟩, stretch_bind (job_head he hp hS) fun st h ↦ ?_⟩
  rcases h with ⟨si, h⟩ | ⟨si, h⟩
  · exact .inr ⟨_, _, h, first (.inl ⟨rfl, rfl⟩)⟩
  · exact .inr ⟨_, _, h, first (.inr ⟨rfl, rfl⟩)⟩

end

end

#guard_axioms state_alloc
#guard_axioms job_words

end ProverAsm.Bus.X64.Table.Prove.Msg
