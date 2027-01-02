module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.JobState
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.SlotWalks
import all ProverAsm.Bus.X64.Table.Prove.Bind.Large.SlotWalks
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Job
import ProverAsm.Bus.X64.Table.Prove.Bind.Going
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The fold of a large table: the workers' slots are allocated (4109 to 4160)

- `Slotted`: the block of the slots, 896 bytes for each thread, is held beside the table sumcheck's own blocks.
- `slots_made`: the allocation. The size does not overflow, as the pool's array of threads is one live block. The one other end is a refused `posix_memalign`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The bytes of a worker's slot. -/
abbrev slotBytes : Nat := 896

/-- The block of the slots, at `q`. -/
abbrev slotsOf (c : TCall) (q : BitVec 64) : BitVec 64 × Nat := (q, slotBytes * c.T)

/-- **The slots are allocated at `q`** (4160 to 4201). The words 480 and 384 are the machine's two counts of threads. -/
structure Slotted [Host] (c : TCall) (r i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8)
    (pv : VecHdr) (m : MachineData) : Prop where
  at_ : JobAt c r i X v σ' lines P d rk sp bytes pv m
  ends : WordsIn c (endWs c) m
  kept : KeptC c (depth c.m0) σ' lines (slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) m
  align : q.toNat % 128 = 0
  r15 : reg m .r15 = recOf P i
  r12 : reg m .r12 = off P.tables (tableBytes * 6)
  r13 : reg m .r13 = BitVec.ofNat 64 (tasksN c r)
  r14 : reg m .r14 = q
  count : FW c m 192 c.T ∧ FW c m 1120 c.T
  two : ∃ perf eff, perf + eff = c.T ∧ FW c m 480 perf ∧ FW c m 384 eff

end

public section

section
variable [Host] {c : TCall} {k r i Sr : Nat} {X : State} {v : BitVec 64 × Nat} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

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
theorem memalign_site : ((callsIn tableCode 0 tableCode.length).contains (4128, some "posix_memalign@GOTPCREL")) = true := by
  set_option maxRecDepth 100000 in decide +kernel

omit [Host] in
/-- The test of a 32-bit answer. -/
theorem zero32 (x : BitVec 64) : CmpOp.eq.apply .W32 (BinOp.and.apply .W32 x x) (BitVec.ofNat 64 0) = decide (x.setWidth 32 = 0) := by
  show (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x &&& BitVec.setWidth 32 x)) == BitVec.setWidth 32 (BitVec.ofNat 64 0)) = _
  rw [BitVec.and_self, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  have e : BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) = BitVec.setWidth 32 x := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    omega
  rw [e]
  rfl

/-- **The slots are allocated.** -/
public theorem slots_made (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 4109 (JobSet c r i X v σ' lines P d rk sp bytes pv) (At k 4160 fun m ↦ ∃ σ'' q, Slotted c r i X v q σ'' lines P d rk sp bytes pv m ∧ reg m .rax = BitVec.ofNat 64 c.T) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have hk := h.at_.held.keptC H
  obtain ⟨t1, t2⟩ := topo_seen H hk
  obtain ⟨hT0, hT⟩ := threads_few hk
  obtain ⟨perf, eff, t0, t8, -, hTT, -⟩ := hk.ready.1.1
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide
  let vs : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), BitVec.ofNat 64 perf, BitVec.ofNat 64 eff, BitVec.ofNat 64 (tasksN c r), addrOf topologyLabel, gotAddr "posix_memalign"]
  have hrs : slotT.regions (gh c vs) = frameReg c.m0 :: [(addrOf topologyLabel, 20), (gotAddr "posix_memalign", 8)] := rfl
  have z0 : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hsum : BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff) = BitVec.ofNat 64 c.T := by rw [add64, ← BitVec.ofNat_add, hTT]
  have hby : BinOp.mul.apply .W64 (BitVec.ofNat 64 c.T) (BitVec.ofNat 64 896) = BitVec.ofNat 64 (slotBytes * c.T) := by rw [mul64, ← BitVec.ofNat_mul, Nat.mul_comm]
  have tn : ∀ {st1 : MachineState} {lf : Leaf} {o n : Nat} {y : Sym}, lf.Holds (slotT.envAt k (gh c vs) m) k st1 → hasWord slotT lf.S 0 (o + 8) y = true → y.eval (slotT.envAt k (gh c vs) m) = BitVec.ofNat 64 n → n < 2 ^ 64 → FW c st1.data o n := fun {_ _ _ _ y} hl hx hv hn ↦ by
    have h1 : FW c _ _ (y.eval (slotT.envAt k (gh c vs) m)).toNat := tmpl_word (st := ⟨m, Host.addrOf 0⟩) H hrs hl hx
    rwa [hv, ofNat_word hn] at h1
  refine table_walk (st := ⟨m, _⟩) H hk h.at_.held.rounds.body.rbp hp wSlot hrs ⟨t1, got_seen H hk hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl ⟨h.regs.r14, h.regs.r15, h.regs.r12, h.r13, trivial⟩
    ⟨?_, .ofNat t8, ?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩, ⟨8, [(192, 200), (384, 392), (480, 488)], depth c.m0, by decide +kernel, by omega, fun st1 hl _ _ _ ↦ ?_⟩,
      ⟨0, [(192, 200), (384, 392), (480, 488), (640, 648)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 _
    rw [z0]
    exact .ofNat t0
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "posix_memalign").toBitVec
    rw [z0]
    exact got_label hk hsm
  · have ec := hl.2.1.1
    change (!(CmpOp.ult.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 10293942005418276)) && _) = true at ec
    rw [hsum, ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true (by omega)] at ec
    cases ec
  · have ec := hl.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 896))
      (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 896))) (BitVec.ofNat 64 0) = true at ec
    rw [hsum, hby, zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by unfold slotBytes; omega)] at this
    exact absurd this (by unfold slotBytes; show ¬ 896 * c.T = 0; omega)
  -- The call.
  let szS : Sym := .bin .mul .W64 (.bin .add .W64 (.var 21) (.var 22)) (.lit 896)
  have esz : szS.eval (slotT.envAt k (gh c vs) m) = BitVec.ofNat 64 (slotBytes * c.T) := by
    show BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 perf) (BitVec.ofNat 64 eff)) (BitVec.ofNat 64 896) = _
    rw [hsum, hby]
  have hdx : reg st1.data .rdx = BitVec.ofNat 64 (slotBytes * c.T) := (hl.1.regs .rdx szS (by decide +kernel)).trans esz
  have h12 : reg st1.data .r12 = BitVec.ofNat 64 (slotBytes * c.T) := (hl.1.regs .r12 szS (by decide +kernel)).trans esz
  have hbx : reg st1.data .rbx = off P.tables (tableBytes * 6) := hl.1.regs .rbx (.var 20) (by decide +kernel)
  have h13 : reg st1.data .r13 = BitVec.ofNat 64 (tasksN c r) := hl.1.regs .r13 (.var 23) (by decide +kernel)
  have h15 : reg st1.data .r15 = recOf P i := hl.1.regs .r15 (.var 19) (by decide +kernel)
  have hdi : reg st1.data .rdi = gf c.m0 640 := (hl.1.regs .rdi (.ptr 0 (640 + 8 : Nat)) (by decide +kernel)).trans (frame_ptr (st := ⟨m, Host.addrOf 0⟩) H hrs 640)
  have hsi : reg st1.data .rsi = BitVec.ofNat 64 128 := hl.1.regs .rsi (.lit 128) (by decide +kernel)
  have w192 : FW c st1.data 192 c.T := tn (y := .bin .add .W64 (.var 21) (.var 22)) hl (by decide +kernel) hsum (by omega)
  have w480 : FW c st1.data 480 perf := tn (y := .var 21) hl (by decide +kernel) rfl (by omega)
  have w384 : FW c st1.data 384 eff := tn (y := .var 22) hl (by decide +kernel) rfl (by omega)
  have hsN : slotBytes * c.T < 2 ^ 64 := by unfold slotBytes; omega
  have hpc : st1.pc = Kraken.label! "posix_memalign" := hl.2.2.1
  have hret : retOf st1.data = Host.addrOf (k + 4129) := hl.2.2.2
  -- After the call.
  have back : ∀ (st2 : MachineState) (own' : List (BitVec 64 × Nat)) (σ2 : RtState) (q : BitVec 64) (L : List (Nat × Nat)), (L = [] ∨ L = [(640, 648)]) → (∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ own') →
      After c.m0 (ownWrites c) ⟨m, Host.addrOf (k + 4109)⟩ st1 "posix_memalign" L (P.blocks c.a.n ++ pv.block 1) st2 → KeptC c (depth c.m0) σ2 lines own' st2.data →
      FW c st2.data 640 q.toNat → ((reg st2.data .rax).setWidth 32 = 0 → q.toNat % 128 = 0 ∧ q ≠ 0 ∧ own' = slotsOf c q :: (P.blocks c.a.n ++ pv.block 1)) →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses) →
      Eventually (step1 Host.exe) (fun st ↦ At k 4160 (fun m ↦ ∃ σ'' q, Slotted c r i X v q σ'' lines P d rk sp bytes pv m ∧ reg m .rax = BitVec.ofNat 64 c.T) st ∨ TableRefused k ⟨m, Host.addrOf (k + 4109)⟩ st) st2 := by
    intro st2 own' σ2 q L hL hown a2 k2 hw hok hno
    have s2 : Stay c L (P.blocks c.a.n ++ pv.block 1) st1.data st2.data := .after a2
    have s2' := s2.more (L' := [(640, 648)]) fun r hr ↦ by rcases hL with rfl | rfl; exacts [absurd hr List.not_mem_nil, hr]
    have s12 := s1.trans s2' fun _ h ↦ h
    let vs2 : List (BitVec 64) := [recOf P i, off P.tables (tableBytes * 6), reg st2.data .rax, q, BitVec.ofNat 64 (tasksN c r), BitVec.ofNat 64 (slotBytes * c.T), BitVec.ofNat 64 c.T]
    have hrs2 : slotBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    have stop : ∀ st3 : MachineState, st3.pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" → reg st3.data .rdi = BitVec.ofNat 64 128 → Reaches st2 st3 → (reg st2.data .rax).setWidth 32 ≠ 0 → TableRefused k ⟨m, Host.addrOf (k + 4109)⟩ st3 :=
      fun st3 h1 h2 h3 h4 ↦ refused_of (i := 4128) memalign_site rfl (refused_raw h1 (by rw [h2]; decide) (hno h4)) (hret ▸ a2.answered _ h4 _ h3)
    refine table_walk H k2 (s12.rbp.trans h.at_.held.rounds.body.rbp) hp wSlotBack hrs2 trivial trivial (a2.pc.trans hret) rfl
      ⟨(a2.regs .r15 rfl).trans h15, (a2.regs .rbx rfl).trans hbx, rfl, (a2.regs .r13 rfl).trans h13, (a2.regs .r12 rfl).trans h12, trivial⟩
      ⟨frame_in H hrs2 (.of hw rfl), frame_in H hrs2 (.ofNat (s2'.word (os := [192]) (by decide) (by decide) w192)), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, rfl, trivial, trivial⟩ (Reaches.refl _)
      ⟨⟨0, [(1120, 1128)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 _ _ ↦ ?_⟩, ⟨0, [(1120, 1128)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 _ _ ↦ ?_⟩,
        ⟨8, [(1120, 1128)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 _ k3 s3 ↦ ?_⟩, trivial⟩
    · have ec := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at ec
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at ec
      exact .done _ (.inr (stop st3 hl3.2.2.1 (hl3.1.regs .rdi (.lit 128) (by decide +kernel)) r3 ec))
    all_goals
      have e0 := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e0
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e0
      obtain ⟨q1, q2, rfl⟩ := hok e0
    · have ec := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 q q) (BitVec.ofNat 64 0) = true at ec
      rw [zero64, decide_eq_true_eq] at ec
      exact absurd ec q2
    · have ksub := k3.sub (own' := P.blocks c.a.n ++ pv.block 1) hown (own_nodup hk)
      have s13 := s12.trans (s3.sub hown) fun _ h ↦ h
      have s23 := s2'.trans (s3.sub hown) fun _ h ↦ h
      have w1120 := tmpl_word (o := 1120) (v := .var 25) H hrs2 hl3 (by decide +kernel)
      refine .done _ (.inl ⟨hl3.2.2, σ2, q, ⟨h.at_.stay he H s13 ksub (by decide), h.ends.stay s13 (os := endOs) (by decide) rfl, k3, q1, hl3.1.regs .r15 (.var 19) (by decide +kernel), hl3.1.regs .r12 (.var 20) (by decide +kernel),
        hl3.1.regs .r13 (.var 23) (by decide +kernel), hl3.1.regs .r14 (.var 22) (by decide +kernel), ⟨s23.word (os := [192]) (by decide) (by decide) w192, ?_⟩,
        perf, eff, hTT.symm, s23.word (os := [480]) (by decide) (by decide) w480, s23.word (os := [384]) (by decide) (by decide) w384⟩, hl3.1.regs .rax (.var 25) (by decide +kernel)⟩)
      have e : ((Sym.var 25).eval (slotBackT.envAt k (gh c vs2) st2.data)).toNat = c.T := ofNat_word (by omega)
      rwa [e] at w1120
  refine memalign_step (n := slotBytes * c.T) (o := 640) (k := 7) H hpm hSr k1 hpc hdi (by decide) (by rw [hsi]; rfl) (by decide) (by rw [hdx, ofNat_word hsN]) (by unfold slotBytes; omega) r1
    (fun st2 σ2 hx hno k2 a2 ↦ back st2 _ σ2 0#64 _ (.inl rfl) (fun _ h ↦ h) a2 k2 ?_ (fun h ↦ absurd h hx) fun _ ↦ hno)
    fun st2 σ2 q hx hal hw k2 a2 ↦ back st2 _ σ2 q _ (.inr rfl) (fun _ h ↦ .tail _ h) a2 k2 hw (fun _ ↦ ⟨hal, (own_live k2 (.head _)).2.2.1, rfl⟩) fun h ↦ absurd hx h
  exact (StayW.after a2).word (os := [640]) (by decide) (by decide) (tn (y := .lit 0) hl (by decide +kernel) rfl (by decide))

end

end

#guard_axioms slots_made

end ProverAsm.Bus.X64.Table.Prove.Bind
