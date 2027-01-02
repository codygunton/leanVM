module

public import ProverAsm.Bus.X64.Table.Prove.Msg.JobState
public import ProverAsm.Bus.X64.Table.Prove.Busy
import ProverAsm.Bus.X64.Table.Prove.Msg.SlotWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SlotWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Msg.GrpsLoop
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Msg.HeldWalk
import ProverAsm.Bus.X64.Table.Prove.Ceil
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round, eight rows a half or more: the workers' slots (1795 to 2203)

- `slots_made`: the slots are allocated. `slots_empty`: each is `None`.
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

@[expose] public section

/-- The bytes of a worker's slot. -/
abbrev slotBytes : Nat := 1280

/-- **The first `t` slots are `None`.** -/
def Empties (d : DataMem) (s : BitVec 64) (t : Nat) : Prop := ∀ w < t, WordAt d (off s (slotBytes * w)) 8 (2 ^ 64 - 1)

/-- **The slots are allocated at `s`**, beside the job's words. -/
structure Slots [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  job : JobW c r i g q rs v [(s, slotBytes * c.T)] σ' lines P d sp bytes pv m
  words : FW c m 1248 c.T ∧ FW c m 96 c.T ∧ FW c m 520 s.toNat ∧ FW c m 352 (slotBytes * c.T)
  align : s.toNat % 128 = 0
  rbx : reg m .rbx = recOf P i

/-- The offsets of `envWs`. -/
def envOs : List Nat := [1064, 1072, 1080, 640, 648, 656, 1472, 1480]

/-- **The environment of the job**: the slots' `Vec` (1064) and their view (640), the address of the view and that of the closures (1472). -/
def envWs (c : TCall) (s : BitVec 64) : List (Nat × BitVec 64) :=
  [(1064, BitVec.ofNat 64 c.T), (1072, s), (1080, BitVec.ofNat 64 c.T), (640, s), (648, 1), (656, BitVec.ofNat 64 c.T), (1472, tf c.m0 640), (1480, tf c.m0 976)]

/-- **The job is there**, while `IN_TASK` is set: with the byte cleared it is this. -/
structure Busy [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  slots : Slots c r i g q rs v s σ' lines P d sp bytes pv (clr (itOf c) m)
  env : WordsIn c (envWs c s) (clr (itOf c) m)
  some : (m.dmem.get? (itOf c)).isSome

/-- The registers with the slots and their number. -/
structure SlotRegs (c : TCall) (s : BitVec 64) (m : MachineData) : Prop where
  r15 : reg m .r15 = s
  r13 : reg m .r13 = BitVec.ofNat 64 c.T

end

public section

section
variable [Host] {c : TCall} {k r i Sr : Nat} {g q v s : BitVec 64} {rs : List (BitVec 64)} {xb : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

omit [Host] in
theorem ownE_two {a b : BitVec 64 × Nat} : (ownE c i g q rs [a, b] P d pv).Perm (b :: ownE c i g q rs [a] P d pv) :=
  (List.Perm.append_right _ (.append_left _ (.append_left _ (.swap b a [])))).trans ownE_cons

theorem JobW.keptC (H : HomeC c) (h : JobW c r i g q rs v xb σ' lines P d sp bytes pv m) : KeptC c (depth c.m0) σ' lines (ownE c i g q rs ((v, 384 * sideOf c r i d) :: xb) P d pv) m := h.buf.ent.act.turn.keptC H

theorem Slots.stay (he : Entry c) (H : HomeC c) (h : Slots c r i g q rs v s σ' lines P d sp bytes pv m) (w : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv) m')
    (hb : ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (hbx : reg m' .rbx = reg m .rbx)
    (hc : (entClear L && clearAll L bufOs && clearAll L cloOs && clearAll L runOs) = true := by decide) (hc' : clearAll L [1248, 96, 520, 352] = true := by decide) : Slots c r i g q rs v s σ'' lines' P d sp bytes pv m' :=
  ⟨h.job.stay he H w hk hb h14 h12 hc, ⟨w.word hc' (by decide) h.words.1, w.word hc' (by decide) h.words.2.1, w.word hc' (by decide) h.words.2.2.1, w.word hc' (by decide) h.words.2.2.2⟩, h.align, hbx.trans h.rbx⟩

omit [Host] in
theorem Empties.keep {d1 d2 : DataMem} {t n : Nat} (h : Empties d1 s t) (hs : Same d1 d2 s n) (hn : slotBytes * t ≤ n) : Empties d2 s t := fun w hw ↦ word_same (h w hw) (hs.part _ _ (by unfold slotBytes at *; omega))

/-- **The slots' bytes are few**: the pool's array has 24 bytes for each thread in one live block. -/
theorem threads_few {own : List (BitVec 64 × Nat)} {m : MachineData} (hk : KeptC c (depth c.m0) σ' lines own m) : 0 < c.T ∧ c.T < 2 ^ 52 := by
  obtain ⟨perf, eff, -, -, -, hT, h0⟩ := hk.ready.1.1
  refine ⟨h0, ?_⟩
  rcases Nat.lt_or_ge c.T 2 with h | h
  · omega
  · have := (hk.la.2.2 _ (hk.ready.1.2.2.2.2.2.2.1 h).2.1).2.2.2.1
    unfold workerBytes at this
    omega

omit [Host] in
/-- `1280 n`, as the code computes it. -/
theorem bytes1280 {n : Nat} : BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (slotBytes * n) := by
  rw [shlE _ (by decide), mul64, (natE _ _).1, add64, (natE _ _).2]
  refine congrArg (BitVec.ofNat 64) ?_
  unfold slotBytes
  omega

omit [Host] in
/-- The same for a number below four, where the code shifts 32 bits. -/
theorem bytes_few {n : Nat} (h : n < 4) : BinOp.add.apply .W64 (BinOp.shl.apply .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (slotBytes * n) := by
  match n, h with
  | 0, _ => decide
  | 1, _ => decide
  | 2, _ => decide
  | 3, _ => decide

/-- **The slots are allocated.** -/
theorem slots_made (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1795 (fun m ↦ JobW c r i g q rs v [] σ' lines P d sp bytes pv m) (At k 2163 fun m ↦ ∃ σ'' s, Slots c r i g q rs v s σ'' lines P d sp bytes pv m ∧
      ∃ perf eff, perf + eff = c.T ∧ reg m .rcx = BitVec.ofNat 64 c.T ∧ reg m .r13 = BitVec.ofNat 64 perf ∧ reg m .r15 = BitVec.ofNat 64 eff) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hk := h.keptC H
  obtain ⟨t1, t2⟩ := topo_seen H hk
  obtain ⟨hT0, hT⟩ := threads_few hk
  obtain ⟨perf, eff, t0, t8, -, hTT, -⟩ := hk.ready.1.1
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  let own := ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv
  let vs : List (BitVec 64) := [addrOf topologyLabel, gotAddr "posix_memalign", BitVec.ofNat 64 perf, BitVec.ofNat 64 eff, recOf P i]
  have hrs : slotT.regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] := rfl
  have hsum : BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 c.T := by rw [add64, ← BitVec.ofNat_add, hTT, Nat.add_comm]
  have hby : BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 8))
      (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) = BitVec.ofNat 64 (slotBytes * c.T) := by rw [hsum, bytes1280]
  have f640 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1795)⟩) H hrs 640
  let L1 : List (Nat × Nat) := [(96, 104), (352, 360), (640, 648)]
  refine table_walk (st := ⟨m, _⟩) H hk h.buf.ent.act.turn.body.rbp hp wSlot hrs ⟨t1, got_seen H hk hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl trivial
    ⟨frame_in H hrs (.of h.buf.ent.lin.record rfl), ?_, .ofNat t8, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ _ _ ↦ ?_⟩, ⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 _ _ _ ↦ ?_⟩, ⟨0, L1, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact .ofNat t0
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  · have ec : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 7205759403792793) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 7205759403792793)) = true := by
      rw [← hsum]
      exact hl1.2.1.1
    rw [ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true (by omega), Bool.not_true, Bool.false_and] at ec
    cases ec
  · have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (slotBytes * c.T)) (BitVec.ofNat 64 (slotBytes * c.T))) (BitVec.ofNat 64 0) = true := by
      rw [← hby]
      exact hl1.2.1.1
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by unfold slotBytes; omega)] at this
    exact absurd this (by unfold slotBytes; show ¬ 1280 * c.T = 0; omega)
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  let szS : Sym := .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 (.var 22) (.var 21)) (.lit 8)) (.bin .mul .W64 (.bin .shl .W64 (.bin .add .W64 (.var 22) (.var 21)) (.lit 8)) (.lit 4))
  have hsN : slotBytes * c.T < 2 ^ 64 := by unfold slotBytes; omega
  have hdx : (reg st1.data .rdx).toNat = slotBytes * c.T := by
    rw [show reg st1.data .rdx = _ from rg (q := .rdx) (v := szS) (by decide +kernel)]
    exact (congrArg BitVec.toNat hby).trans (ofNat_word hsN)
  have w96 : FW c st1.data 96 c.T := by
    have h1 : FW c st1.data 96 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)).toNat := tmpl_word H hrs hl1 (o := 96) (v := .bin .add .W64 (.var 22) (.var 21)) (by decide +kernel)
    rwa [hsum, ofNat_word (by omega)] at h1
  have w352 : FW c st1.data 352 (slotBytes * c.T) := by
    have h1 : FW c st1.data 352 (szS.eval (slotT.envAt k (gh c vs) m)).toNat := tmpl_word H hrs hl1 (o := 352) (v := szS) (by decide +kernel)
    rwa [show szS.eval (slotT.envAt k (gh c vs) m) = _ from hby, ofNat_word hsN] at h1
  have w640 : FW c st1.data 640 0 := tmpl_word H hrs hl1 (o := 640) (v := .lit 0) (by decide +kernel)
  have hbp1 : reg st1.data .rbp = rspOf c.m0 - 8#64 := s1.rbp.trans h.buf.ent.act.turn.body.rbp
  have hbx1 : reg st1.data .rbx = recOf P i := rg (v := .var 23) (by decide +kernel)
  have h13 : reg st1.data .r13 = BitVec.ofNat 64 perf := rg (v := .var 21) (by decide +kernel)
  have h15 : reg st1.data .r15 = BitVec.ofNat 64 eff := rg (v := .var 22) (by decide +kernel)
  -- Back from the call.
  have back : ∀ (st2 : MachineState) (σ2 : RtState) (own2 : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (s : BitVec 64), KeptC c (depth c.m0) σ2 lines own2 st2.data → After c.m0 (ownWrites c) ⟨m, Host.addrOf (k + 1795)⟩ st1 "posix_memalign" L own st2 →
      (L = [] ∨ L = [(640, 648)]) → FW c st2.data 640 s.toNat → (∀ b ∈ own, b ∈ own2) → ((reg st2.data .rax).setWidth 32 = 0 → s ≠ 0 ∧ s.toNat % 128 = 0 ∧ (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv).Perm own2) →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses) →
      Eventually (step1 Host.exe) (fun st ↦ At k 2163 (fun m ↦ ∃ σ'' s, Slots c r i g q rs v s σ'' lines P d sp bytes pv m ∧ ∃ perf eff, perf + eff = c.T ∧ reg m .rcx = BitVec.ofNat 64 c.T ∧ reg m .r13 = BitVec.ofNat 64 perf ∧ reg m .r15 = BitVec.ofNat 64 eff) st ∨
        TableRefused k ⟨m, Host.addrOf (k + 1795)⟩ st) st2 := by
    intro st2 σ2 own2 L s k2 a2 hL x1 ho hv hn2
    have s2 : Stay c [(640, 648)] own st1.data st2.data := (Stay.after a2).more fun r hr ↦ by rcases hL with rfl | rfl <;> [cases hr; exact hr]
    have s12 := s1.trans s2 fun _ h ↦ h
    let vs2 : List (BitVec 64) := [0, reg st2.data .rax, s, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff, BitVec.ofNat 64 (slotBytes * c.T), recOf P i]
    have hrs2 : slotBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    let L3 : List (Nat × Nat) := [(520, 528), (1248, 1256)]
    refine table_walk H k2 (s2.rbp.trans hbp1) hp wSlotBack hrs2 trivial trivial (a2.pc.trans hl1.2.2.2) rfl ⟨rfl, (a2.regs .r13 rfl).trans h13, (a2.regs .r15 rfl).trans h15, (a2.regs .rbx rfl).trans hbx1, trivial⟩
      ⟨frame_in H hrs2 (.of x1 rfl), frame_in H hrs2 (.ofNat (s2.word (os := [352]) (by decide) (by decide) w352)), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, rfl, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨0, L3, depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, L3, depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨8, L3, depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    · have e := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at e
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at e
      refine .done _ (.inr (refused_of (memalign_sites 1813 (by decide)) rfl (refused_raw hl3.2.2.1 ?_ (hn2 e)) (hl1.2.2.2 ▸ a2.answered (fun v ↦ v.setWidth 32 ≠ 0) e st3 r3)))
      rw [show reg st3.data .rdi = BitVec.ofNat 64 128 from tmpl_reg hl3 (show wSlotBack.S0.reg .rdi = some (.lit 128) by decide +kernel)]
      decide
    all_goals
      have e := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
      obtain ⟨hv0, hal, hpm⟩ := hv e
    · have e' := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 s s) (BitVec.ofNat 64 0) = true at e'
      rw [zero64, decide_eq_true_eq] at e'
      exact absurd e' hv0
    have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx : wSlotBack.S2.reg q = some (.reg q)) (hx1 : wSlot.S2.reg q = some (.reg q)) ↦ ((rg3 hx).trans (a2.regs q hc)).trans (rg hx1)
    have s3' := s3.sub (bs' := own) ho
    have s0 := s12.trans s3' fun _ h ↦ h
    have hJ : JobW c r i g q rs v [(s, slotBytes * c.T)] σ2 lines P d sp bytes pv st3.data := h.stay he H s0 (k3.perm hpm) (fun _ hb ↦ ownE_cons.mem_iff.mpr (.tail _ hb)) (rr (q := .r14) rfl (by decide +kernel) (by decide +kernel)) (rr (q := .r12) rfl (by decide +kernel) (by decide +kernel))
    have hsum' : (Sym.bin .add .W64 (.var 23) (.var 22)).eval (slotBackT.envAt k (gh c vs2) st2.data) = BitVec.ofNat 64 c.T := hsum
    have w1248 : FW c st3.data 1248 c.T := by
      have h1 := tmpl_word H hrs2 hl3 (o := 1248) (v := .bin .add .W64 (.var 23) (.var 22)) (by decide +kernel)
      rwa [hsum', ofNat_word (by omega)] at h1
    exact .done _ (.inl ⟨hl3.2.2, σ2, s, ⟨hJ, ⟨w1248, (s2.trans s3' fun _ h ↦ h).word (os := [96]) (by decide) (by decide) w96, tmpl_word H hrs2 hl3 (o := 520) (v := .var 21) (by decide +kernel), (s2.trans s3' fun _ h ↦ h).word (os := [352]) (by decide) (by decide) w352⟩, hal, rg3 (v := .var 25) (by decide +kernel)⟩,
      perf, eff, hTT.symm, (rg3 (v := .bin .add .W64 (.var 23) (.var 22)) (by decide +kernel)).trans hsum', rg3 (v := .var 22) (by decide +kernel), rg3 (v := .var 23) (by decide +kernel)⟩)
  refine memalign_step (n := slotBytes * c.T) (o := 640) (k := 7) H hpm hSr k1 hl1.2.2.1 ((rg (q := .rdi) (v := .ptr 0 648) (by decide +kernel)).trans f640) (show 640 + 8 ≤ 3840 by decide)
    (by rw [show reg st1.data .rsi = _ from rg (q := .rsi) (v := .lit 128) (by decide +kernel)]; rfl) (by decide) hdx (by unfold slotBytes; omega) r1 (fun st2 σ2 hx hno k2 a2 ↦ ?_) fun st2 σ2 s hx hal hw k2 a2 ↦ ?_
  · have s2 : Stay c [] own st1.data st2.data := .after a2
    exact back st2 σ2 _ _ 0 k2 a2 (.inl rfl) (s2.word (os := [640]) (by decide) (by decide) w640) (fun _ h ↦ h) (fun e ↦ absurd e hx) fun _ ↦ hno
  · exact back st2 σ2 _ _ s k2 a2 (.inr rfl) hw (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ ↦ ⟨(own_live k2 (.head _)).2.2.1, hal, ownE_two⟩) fun e ↦ absurd hx e

/-- **What the loops over the slots keep**, `t` slots empty. -/
abbrev Filling (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (t : Nat) (m : MachineData) : Prop := Slots c r i g q rs v s σ' lines P d sp bytes pv m ∧ Empties m.dmem s t

/-- **The head of the loop over four slots**, `4 t` of them empty. -/
structure Four (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (t : Nat) (m : MachineData) : Prop where
  lt : 4 * t < c.T / 4 * 4
  fill : Filling c r i g q rs v s σ' lines P d sp bytes pv (4 * t) m
  rsi : reg m .rsi = off s (slotBytes * (4 * t))
  rcx : reg m .rcx = BitVec.ofNat 64 (4 * t)
  rdx : reg m .rdx = BitVec.ofNat 64 (c.T / 4 * 4)
  rax : reg m .rax = BitVec.ofNat 64 (c.T % 4)

/-- **The head of the loop over the last slots**, `u` of them empty. -/
structure One (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (u : Nat) (m : MachineData) : Prop where
  lt : u < c.T % 4
  fill : Filling c r i g q rs v s σ' lines P d sp bytes pv (c.T / 4 * 4 + u) m
  rcx : reg m .rcx = off s (slotBytes * (c.T / 4 * 4))
  rdx : reg m .rdx = BitVec.ofNat 64 (slotBytes * u)
  rax : reg m .rax = BitVec.ofNat 64 (slotBytes * (c.T % 4))

/-- **A step that empties slots**: the slots `t` to `t'`, by writes to the region of `n` bytes at slot `t`. -/
theorem fill_step (he : Entry c) (H : HomeC c) {t t' n : Nat} (h : Filling c r i g q rs v s σ' lines P d sp bytes pv t m) (ht' : t' ≤ c.T) (hn : slotBytes * t + n ≤ slotBytes * c.T) (hn0 : 0 < n)
    (hk : KeptC c (depth c.m0) σ' lines (ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv) m')
    (hs : ∀ bs : List (BitVec 64 × Nat), (∀ b ∈ bs, b ∈ ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv ∧ ∀ x, InRange b.1 b.2 x → ¬ InRange (off s (slotBytes * t)) n x) → Stay c [] bs m m')
    (same : ∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange (off s (slotBytes * t)) n x → m'.dmem.get? x = m.dmem.get? x) (hw : ∀ w, t ≤ w → w < t' → WordAt m'.dmem (off s (slotBytes * w)) 8 (2 ^ 64 - 1))
    (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (hbx : reg m' .rbx = reg m .rbx) : Filling c r i g q rs v s σ' lines P d sp bytes pv t' m' := by
  have k0 := h.1.job.keptC H
  let own := ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv
  have hso : (s, slotBytes * c.T) ∈ own := ownE_two.mem_iff.mpr (.head _)
  have hnd := List.nodup_cons.mp (ownE_two.nodup_iff.mp (own_nodup k0))
  have hwr := (own_live k0 hso).2.1
  unfold NoWrap at hwr
  simp only at hwr
  unfold slotBytes at *
  have e1 : (off s (1280 * t)).toNat = s.toNat + 1280 * t := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ x, InRange (off s (1280 * t)) n x → InRange s (1280 * c.T) x := fun x hx ↦ by
    rw [inRange_iff (by rw [e1]; omega), e1] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  have w : Stay c [] (ownE c i g q rs [(v, 384 * sideOf c r i d)] P d pv) m m' := hs _ fun b hb ↦ ⟨ownE_two.mem_iff.mpr (.tail _ hb), fun x hx hx' ↦ hnd.1 (own_eq k0 (ownE_two.mem_iff.mpr (.tail _ hb)) hso hx (hin x hx') ▸ hb)⟩
  refine ⟨h.1.stay he H w hk (fun _ hb ↦ ownE_cons.mem_iff.mpr (.tail _ hb)) h14 h12 hbx, fun u hu ↦ ?_⟩
  rcases Nat.lt_or_ge u t with h1 | h1
  · refine word_same (h.2 u h1) (Same.of_range fun x hx ↦ ?_)
    have e2 : (off s (slotBytes * u)).toNat = s.toNat + 1280 * u := toNat_add_ofNat _ _ (by unfold slotBytes; omega)
    rw [inRange_iff (by rw [e2]; omega), e2] at hx
    refine same x (k0.own_stk H hso (show InRange s (1280 * c.T) x from (inRange_iff (by omega)).mpr (by omega))) fun hy ↦ ?_
    rw [inRange_iff (by rw [e1]; omega), e1] at hy
    omega
  · exact hw u h1 hu

/-- The state once all are empty. -/
abbrev EmptyAt (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v s : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop := Filling c r i g q rs v s σ' lines P d sp bytes pv c.T m

omit [Host] in
theorem tail_num {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) {x : Bool} (h : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b)) = x) : decide (a ≠ b) = x := by
  rw [eq64] at h
  rw [← h, ← decide_not, decide_eq_decide]
  refine not_congr ⟨fun e ↦ by rw [e], fun e ↦ ?_⟩
  have := congrArg BitVec.toNat e
  rwa [ofNat_word (by omega), ofNat_word (by omega)] at this

/-- **One slot.** -/
theorem one_turn (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {u : Nat} : Stretch k 2197 (One c r i g q rs v s σ' lines P d sp bytes pv u) fun st ↦
    At k 2197 (One c r i g q rs v s σ' lines P d sp bytes pv (u + 1)) st ∨ At k 2203 (EmptyAt c r i g q rs v s σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.fill.1.job.keptC H
  obtain ⟨hT0, hT⟩ := threads_few hk
  have hu := h.lt
  let t := c.T / 4 * 4 + u
  have ht : t < c.T := by omega
  let own := ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv
  have hso : (s, slotBytes * c.T) ∈ own := ownE_two.mem_iff.mpr (.head _)
  have hwr := (own_live hk hso).2.1
  unfold NoWrap slotBytes at hwr
  simp only at hwr
  have e1 : (off s (1280 * t)).toNat = s.toNat + 1280 * t := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ x, InRange (off s (slotBytes * t)) 8 x → InRange s (slotBytes * c.T) x := fun x hx ↦ by
    unfold slotBytes at hx ⊢
    rw [inRange_iff (by rw [e1]; omega), e1] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  let vs : List (BitVec 64) := [off s (slotBytes * t), off s (slotBytes * (c.T / 4 * 4)), BitVec.ofNat 64 (slotBytes * u), BitVec.ofNat 64 (slotBytes * (c.T % 4))]
  have hrs : oneT.regions (gh c vs) = frameReg c.m0 :: [(off s (slotBytes * t), 8)] := rfl
  have hreg : (oneT.regions (gh c vs))[1]? = some (off s (slotBytes * t), 8) := rfl
  have enx : BinOp.add.apply .W64 (BitVec.ofNat 64 1280) (BitVec.ofNat 64 (slotBytes * u)) = BitVec.ofNat 64 (slotBytes * (u + 1)) := by
    rw [add64, (natE _ _).2]
    refine congrArg (BitVec.ofNat 64) ?_
    unfold slotBytes
    omega
  have key : ∀ (st1 : MachineState) (S : SState), Match (oneT.envAt k (gh c vs) m) S st1.data → hasWord oneT S 1 0 (.lit 18446744073709551615) = true → KeptC c (depth c.m0) σ' lines own st1.data →
      (∀ bs : List (BitVec 64 × Nat), (∀ b ∈ bs, b ∈ own ∧ ∀ x, InRange b.1 b.2 x → ¬ InRange (off s (slotBytes * t)) 8 x) → Stay c [] bs m st1.data) → (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange (off s (slotBytes * t)) 8 x → st1.data.dmem.get? x = m.dmem.get? x) →
      reg st1.data .r14 = reg m .r14 → reg st1.data .r12 = reg m .r12 → reg st1.data .rbx = reg m .rbx → Filling c r i g q rs v s σ' lines P d sp bytes pv (t + 1) st1.data := by
    intro st1 S hM hw k1 hs same e14 e12 ebx
    refine fill_step he H h.fill (n := 8) (by omega) (by unfold slotBytes; omega) (by decide) k1 hs same (fun w h1 h2 ↦ ?_) e14 e12 ebx
    have := leaf_word hM hw hreg
    rwa [show off s (slotBytes * t) + BitVec.ofNat 64 0 = _ from BitVec.add_zero _, show t = w by omega] at this
  refine held_walk (A := oneT) (vs := vs) (st := ⟨m, _⟩) [(1, 8)] (V := InRange (off s (slotBytes * t)) 8) (fun x hx ↦ ⟨_, hso, hin x hx⟩) H hk h.fill.1.job.buf.ent.act.turn.body.rbp hp wOne hrs
    ⟨(own_seen H hk hso).part (o := slotBytes * t) (k := 8) (by unfold slotBytes; simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨by decide, fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg)); exact ⟨le_rfl, fun _ h ↦ h⟩⟩) rfl rfl
    ⟨h.rcx, h.rdx, h.rax, trivial⟩ trivial trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], [(1, 0, 8)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, ⟨8, [], [(1, 0, 8)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, trivial⟩
  · show BinOp.add.apply .W64 (off s (slotBytes * (c.T / 4 * 4))) (BitVec.ofNat 64 (slotBytes * u)) = off s (slotBytes * t) + BitVec.ofInt 64 0
    rw [add_ofInt_zero, add64]
    exact (off_off _ _ _).trans (congrArg (off s) (Nat.mul_add _ _ _).symm)
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
    have hF := key st1 _ hl.1 (by decide +kernel) k1 s' same (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)) (rg (v := .reg .rbx) (by decide +kernel))
    have ec := hl.2.1.1
    have e2 : ∀ b, (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (slotBytes * (c.T % 4))) (BinOp.add.apply .W64 (BitVec.ofNat 64 1280) (BitVec.ofNat 64 (slotBytes * u)))) = b → decide (slotBytes * (c.T % 4) ≠ slotBytes * (u + 1)) = b := fun b hb ↦
      tail_num (by unfold slotBytes; omega) (by unfold slotBytes; omega) (by rwa [enx] at hb)
    have ec := e2 _ ec
    unfold slotBytes at ec
  · have ec := of_decide_eq_true ec
    exact .done _ (.inl (.inl ⟨hl.2.2, by omega, hF, rg (v := .var 20) (by decide +kernel), (rg (v := .bin .add .W64 (.lit 1280) (.var 21)) (by decide +kernel)).trans enx, rg (v := .var 22) (by decide +kernel)⟩))
  · have ec := of_decide_eq_false ec
    have e : t + 1 = c.T := by omega
    exact .done _ (.inl (.inr ⟨hl.2.2, (e ▸ hF : Filling c r i g q rs v s σ' lines P d sp bytes pv c.T _)⟩))

/-- **Four slots.** -/
theorem four_turn (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) {t : Nat} : Stretch k 2179 (Four c r i g q rs v s σ' lines P d sp bytes pv t) fun st ↦
    At k 2179 (Four c r i g q rs v s σ' lines P d sp bytes pv (t + 1)) st ∨ At k 2197 (One c r i g q rs v s σ' lines P d sp bytes pv 0) st ∨ At k 2203 (EmptyAt c r i g q rs v s σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hk := h.fill.1.job.keptC H
  obtain ⟨hT0, hT⟩ := threads_few hk
  have ht := h.lt
  let own := ownE c i g q rs [(v, 384 * sideOf c r i d), (s, slotBytes * c.T)] P d pv
  have hso : (s, slotBytes * c.T) ∈ own := ownE_two.mem_iff.mpr (.head _)
  have hwr := (own_live hk hso).2.1
  unfold NoWrap slotBytes at hwr
  simp only at hwr
  have e1 : (off s (1280 * (4 * t))).toNat = s.toNat + 1280 * (4 * t) := toNat_add_ofNat _ _ (by omega)
  have hin : ∀ x, InRange (off s (slotBytes * (4 * t))) 3848 x → InRange s (slotBytes * c.T) x := fun x hx ↦ by
    unfold slotBytes at hx ⊢
    rw [inRange_iff (by rw [e1]; omega), e1] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  let vs : List (BitVec 64) := [off s (slotBytes * (4 * t)), BitVec.ofNat 64 (4 * t), BitVec.ofNat 64 (c.T / 4 * 4), BitVec.ofNat 64 (c.T % 4), s]
  have hrs : fourT.regions (gh c vs) = frameReg c.m0 :: [(off s (slotBytes * (4 * t)), 3848)] := rfl
  have hreg : (fourT.regions (gh c vs))[1]? = some (off s (slotBytes * (4 * t)), 3848) := rfl
  have enx : BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t)) = BitVec.ofNat 64 (4 * (t + 1)) := by
    rw [add64, (natE _ _).2]
    refine congrArg (BitVec.ofNat 64) ?_
    omega
  have key : ∀ (st1 : MachineState) (S : SState), Match (fourT.envAt k (gh c vs) m) S st1.data → ((List.range 4).all fun j ↦ hasWord fourT S 1 (1280 * j) (.lit 18446744073709551615)) = true → KeptC c (depth c.m0) σ' lines own st1.data →
      (∀ bs : List (BitVec 64 × Nat), (∀ b ∈ bs, b ∈ own ∧ ∀ x, InRange b.1 b.2 x → ¬ InRange (off s (slotBytes * (4 * t))) 3848 x) → Stay c [] bs m st1.data) → (∀ x, ¬ scratchRet c.m0 c.S x → ¬ InRange (off s (slotBytes * (4 * t))) 3848 x → st1.data.dmem.get? x = m.dmem.get? x) →
      reg st1.data .r14 = reg m .r14 → reg st1.data .r12 = reg m .r12 → reg st1.data .rbx = reg m .rbx → Filling c r i g q rs v s σ' lines P d sp bytes pv (4 * (t + 1)) st1.data := by
    intro st1 S hM hw k1 hs same e14 e12 ebx
    refine fill_step he H h.fill (n := 3848) (by omega) (by unfold slotBytes; omega) (by decide) k1 hs same (fun w h1 h2 ↦ ?_) e14 e12 ebx
    have := leaf_word hM (List.all_eq_true.mp hw (w - 4 * t) (List.mem_range.mpr (by omega))) hreg
    rw [show off s (slotBytes * (4 * t)) + BitVec.ofNat 64 (1280 * (w - 4 * t)) = off s (slotBytes * (4 * t) + 1280 * (w - 4 * t)) from off_off _ _ _, show slotBytes * (4 * t) + 1280 * (w - 4 * t) = slotBytes * w by unfold slotBytes; omega] at this
    exact this
  refine held_walk (A := fourT) (vs := vs) (st := ⟨m, _⟩) [(1, 3848)] (V := InRange (off s (slotBytes * (4 * t))) 3848) (fun x hx ↦ ⟨_, hso, hin x hx⟩) H hk h.fill.1.job.buf.ent.act.turn.body.rbp hp wFour hrs
    ⟨(own_seen H hk hso).part (o := slotBytes * (4 * t)) (k := 3848) (by unfold slotBytes; simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨by decide, fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg)); exact ⟨le_rfl, fun _ h ↦ h⟩⟩) rfl rfl
    ⟨h.rsi.trans (add_ofInt_zero _).symm, h.rcx, h.rdx, h.rax, trivial⟩ ⟨frame_in H hrs (.of h.fill.1.words.2.2.1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], [(1, 0, 3848)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, ⟨8, [], [(1, 0, 3848)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩,
      ⟨8, [], [(1, 0, 3848)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, trivial⟩
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
    have hF := key st1 _ hl.1 (by decide +kernel) k1 s' same (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)) (rg (v := .reg .rbx) (by decide +kernel))
    have e2 : ∀ b, (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 (c.T / 4 * 4)) (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t)))) = b → decide (c.T / 4 * 4 ≠ 4 * (t + 1)) = b := fun b hb ↦ tail_num (by omega) (by omega) (by rwa [enx] at hb)
    have e3 : ∀ b, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (c.T % 4)) (BitVec.ofNat 64 (c.T % 4))) (BitVec.ofNat 64 0) = b → decide (c.T % 4 = 0) = b := fun b hb ↦ by
      rw [zero64] at hb
      rw [← hb, decide_eq_decide]
      refine ⟨fun e ↦ by rw [e]; rfl, fun e ↦ ?_⟩
      have := congrArg BitVec.toNat e
      rwa [ofNat_word (by omega)] at this
  · have ec := of_decide_eq_true (e2 _ hl.2.1.1)
    refine .done _ (.inl (.inl ⟨hl.2.2, by omega, hF, (rg (v := .ptr 1 5120) (by decide +kernel)).trans ?_, (rg (v := .bin .add .W64 (.lit 4) (.var 20)) (by decide +kernel)).trans enx, rg (v := .var 21) (by decide +kernel), rg (v := .var 22) (by decide +kernel)⟩))
    show off s (slotBytes * (4 * t)) + BitVec.ofNat 64 5120 = _
    exact (off_off _ _ _).trans (congrArg (off s) (by unfold slotBytes; omega))
  · have ec := of_decide_eq_false (e2 _ hl.2.1.2.1)
    have e0 := of_decide_eq_true (e3 _ hl.2.1.1)
    have e : 4 * (t + 1) = c.T := by omega
    exact .done _ (.inl (.inr (.inr ⟨hl.2.2, (e ▸ hF : Filling c r i g q rs v s σ' lines P d sp bytes pv c.T _)⟩)))
  · have ec := of_decide_eq_false (e2 _ hl.2.1.2.1)
    have e0 := of_decide_eq_false (e3 _ hl.2.1.1)
    have e : 4 * (t + 1) = c.T / 4 * 4 + 0 := by omega
    refine .done _ (.inl (.inr (.inl ⟨hl.2.2, by omega, e ▸ hF, (rg (v := .bin .add .W64 (.var 23) (.bin .shl .W64 (.bin .add .W64 (.bin .add .W64 (.lit 4) (.var 20)) (.bin .mul .W64 (.bin .add .W64 (.lit 4) (.var 20)) (.lit 4))) (.lit 8))) (by decide +kernel)).trans ?_,
      rg (v := .lit 0) (by decide +kernel), (rg (v := .bin .add .W64 (.bin .shl .W32 (.var 22) (.lit 8)) (.bin .mul .W64 (.bin .shl .W32 (.var 22) (.lit 8)) (.lit 4))) (by decide +kernel)).trans (bytes_few (Nat.mod_lt _ (by decide)))⟩)))
    show BinOp.add.apply .W64 s (BinOp.shl.apply .W64 (BinOp.add.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t))) (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 4) (BitVec.ofNat 64 (4 * t))) (BitVec.ofNat 64 4))) (BitVec.ofNat 64 8)) = _
    rw [enx, mul64, (natE _ _).1, add64 (BitVec.ofNat 64 _), (natE _ _).2, shlE _ (by decide), add64]
    refine congrArg (s + BitVec.ofNat 64 ·) ?_
    unfold slotBytes
    omega

/-- **The choice of the loops** (2163). -/
theorem fill_head (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2163 (fun m ↦ Slots c r i g q rs v s σ' lines P d sp bytes pv m ∧
      ∃ perf eff, perf + eff = c.T ∧ reg m .rcx = BitVec.ofNat 64 c.T ∧ reg m .r13 = BitVec.ofNat 64 perf ∧ reg m .r15 = BitVec.ofNat 64 eff) fun st ↦
    At k 2179 (Four c r i g q rs v s σ' lines P d sp bytes pv 0) st ∨ At k 2197 (One c r i g q rs v s σ' lines P d sp bytes pv 0) st := by
  rintro m ⟨h, perf, eff, hTT, hcx, h13, h15⟩
  have H : HomeC c := he.home hS
  have hk := h.job.keptC H
  obtain ⟨hT0, hT⟩ := threads_few hk
  let vs : List (BitVec 64) := [0, BitVec.ofNat 64 c.T, s, BitVec.ofNat 64 perf, BitVec.ofNat 64 eff]
  have hrs : fillT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have e3 : ∀ b, (!CmpOp.ult.apply .W64 (BinOp.sub.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 3)) = b → decide (4 ≤ c.T) = b := fun b hb ↦ by
    rw [add64, (natE _ _).2, sub64, subE (by omega), ult64, ofNat_word (by omega), ofNat_word (by decide)] at hb
    rw [← hb, ← decide_not, decide_eq_decide]
    omega
  have eand : BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (c.T % 4) := by
    show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 c.T))) &&& 3#32) = _
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, show (3#32 : BitVec 32).toNat = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have emask : BinOp.and.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 9007199254740988) = BitVec.ofNat 64 (c.T / 4 * 4) := by
    rw [and64]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
    simp only [hj, decide_true, Bool.true_and]
    rw [show c.T / 4 * 4 = c.T / 2 ^ 2 * 2 ^ 2 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, show (9007199254740988 : Nat) = (2 ^ 51 - 1) * 2 ^ 2 from rfl, Nat.testBit_mul_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases h2 : 2 ≤ j
    · simp only [h2, decide_true, Bool.true_and, show j - 2 + 2 = j by omega]
      by_cases h3 : j - 2 < 51
      · simp [h3]
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hT (Nat.pow_le_pow_right (by decide) (by omega)))]
        rfl
    · simp [h2]
  refine table_walk (st := ⟨m, _⟩) H hk h.job.buf.ent.act.turn.body.rbp hp wFill hrs trivial trivial rfl rfl ⟨hcx, h13, h15, trivial⟩ ⟨frame_in H hrs (.ofNat h.words.2.1), frame_in H hrs (.of h.words.2.2.1 rfl), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · have ec := hl.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ c.T = 0; omega)
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
    have hF : Slots c r i g q rs v s σ' lines P d sp bytes pv st1.data := h.stay he H s1 k1 (fun _ hb ↦ ownE_two.mem_iff.mpr (.tail _ (ownE_cons.mem_iff.mpr (.tail _ hb)))) (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)) (rg (v := .reg .rbx) (by decide +kernel))
  · have ec := of_decide_eq_true (e3 _ hl.2.1.1)
    exact .done _ (.inl (.inl ⟨hl.2.2, by omega, ⟨hF, fun w hw ↦ absurd hw (by omega)⟩, (rg (v := .var 21) (by decide +kernel)).trans (by show s = off s 0; exact (BitVec.add_zero _).symm), rg (v := .lit 0) (by decide +kernel),
      (rg (v := .bin .and .W64 (.var 20) (.lit 9007199254740988)) (by decide +kernel)).trans emask, (rg (v := .bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 3)) (by decide +kernel)).trans eand⟩))
  · have ec := of_decide_eq_false (e3 _ hl.2.1.1)
    have e0 : c.T / 4 * 4 = 0 := by omega
    exact .done _ (.inl (.inr ⟨hl.2.2, by omega, ⟨hF, fun w hw ↦ absurd hw (by omega)⟩, (rg (v := .var 21) (by decide +kernel)).trans (by rw [e0]; exact (BitVec.add_zero _).symm), rg (v := .lit 0) (by decide +kernel),
      (rg (v := .bin .add .W64 (.bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 3)) (.lit 8)) (.bin .mul .W64 (.bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.var 20)) (.lit 3)) (.lit 8)) (.lit 4))) (by decide +kernel)).trans (by
        show BinOp.add.apply .W64 (BinOp.shl.apply .W32 (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W32 (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BitVec.ofNat 64 c.T)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 4)) = _
        rw [eand]; exact bytes_few (Nat.mod_lt _ (by decide)))⟩))

/-- **All slots are `None`** (1795 to 2203). -/
theorem slots_empty (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1795 (fun m ↦ JobW c r i g q rs v [] σ' lines P d sp bytes pv m) (At k 2203 fun m ↦ ∃ σ'' s, EmptyAt c r i g q rs v s σ'' lines P d sp bytes pv m) := by
  have hS : 3952 ≤ c.S := by omega
  have ones : ∀ {σ2 s} n u, c.T % 4 - u = n → Stretch k 2197 (One c r i g q rs v s σ2 lines P d sp bytes pv u) (At k 2203 fun m ↦ ∃ σ'' s, EmptyAt c r i g q rs v s σ'' lines P d sp bytes pv m) := fun {σ2 s} n ↦ by
    induction n with
    | zero => exact fun u hn m h ↦ absurd h.lt (by omega)
    | succ n ih => exact fun u hn ↦ stretch_bind (one_turn he hp hS) fun st h ↦ h.elim (fun h ↦ .inr ⟨_, _, h, ih (u + 1) (by omega)⟩) fun h ↦ .inl ⟨h.1, σ2, s, h.2⟩
  have fours : ∀ {σ2 s} n t, c.T - t = n → Stretch k 2179 (Four c r i g q rs v s σ2 lines P d sp bytes pv t) (At k 2203 fun m ↦ ∃ σ'' s, EmptyAt c r i g q rs v s σ'' lines P d sp bytes pv m) := fun {σ2 s} n ↦ by
    induction n with
    | zero => exact fun t hn m h ↦ absurd h.lt (by omega)
    | succ n ih =>
      refine fun t hn ↦ stretch_bind (four_turn he hp hS) fun st h ↦ ?_
      rcases h with h | h | h
      · exact .inr ⟨_, _, h, ih (t + 1) (by omega)⟩
      · exact .inr ⟨_, _, h, ones _ 0 rfl⟩
      · exact .inl ⟨h.1, σ2, s, h.2⟩
  refine stretch_bind (slots_made he hp hpm hSr) fun st ⟨hpc, σ2, s, h⟩ ↦ .inr ⟨2163, _, ⟨hpc, h⟩, stretch_bind (fill_head he hp hS) fun st h ↦ ?_⟩
  rcases h with h | h
  · exact .inr ⟨_, _, h, fours _ 0 rfl⟩
  · exact .inr ⟨_, _, h, ones _ 0 rfl⟩

end

end

#guard_axioms slots_empty

end ProverAsm.Bus.X64.Table.Prove.Msg
