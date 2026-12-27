module

public import ProverAsm.Commit.X64.Absorb.AS
public import ProverAsm.Commit.X64.Keep.SegCont
public import ProverAsm.Runtime.MerkleInst.Segments
public import Elf.X64.Sym.AccFrame
public import Elf.X64.Sym.Cfg.Step1

open Kraken.X64 (Operation)

/-!
# The claim's `xchgb` against the model's claim step

One sink call with the read bytes in its job, no other call's step between its entry and its claim's `xchgb`.

- `stepAt_acc`: an instruction that the symbolic executor steps is one machine step whose accesses are in the
  environment's regions. `Absorb.cX_swap` uses it with one region, the flag's byte.
- `Absorb.cX_swap`: the `xchgb` at `cX` reads and writes the flag's byte alone, leaves `1` there, and is at `cXs`.
  `Absorb.cXs_clear`: from there, the old flag clear, the machine is at `cS`, without the panic of a flag already set.
- `samePRep_start`: the block's task at its first step in the memory at the call's entry is at its first step in the
  model's state after the allocation. So the flag is clear at the `xchgb` (`claim_swap_read`).
- `samePRep_claim`: with flag `t` set in the machine's memory and nothing else changed, memory represents the model's
  state after the claim's step (`cstep`) of task `t`, for a claim that has `t` in its window. With the flags allocated
  that step writes the flag alone.
- `claim_owns_read`: a claim of the window's dispatch has the block of each of its calls.
- `claim_swap_read`: the run from the closure's entry (`claim_cont_read`), the flag clear at the `xchgb`, and the one
  step after it. Its premises are those of `claim_cont_read`. The last part, on the model's claim step, asks that the
  claim has the block (`claim_swap_rep` has these as premises).

Not here: other calls' steps, and the block's leaves and climb after the claim.
-/

/-! ## One instruction, its accesses confined -/

namespace NativeRustcX64.Sym

public section

/-- A step's checked accesses, and the same step's postcondition, together. -/
theorem allAcc_conj {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects} (h : e.AllAcc Rd Wr Q)
    (hp : e.All P) : e.AllAcc Rd Wr fun s ↦ P s ∧ Q s := by
  induction e with
  | done a => exact ⟨hp, h⟩
  | @undefined _ _ cont ih => exact fun v => ih v (h v) (hp v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2 hp⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2 hp⟩
  | require_exec_access p cont ih => exact ih () h hp
  | _ => exact h.elim

/-- `AllAcc` is monotone in its postcondition. -/
theorem allAcc_mono {Rd Wr : BitVec 64 → Prop} {P Q : MachineState → Prop} {e : Effects}
    (h : e.AllAcc Rd Wr P) (hpq : ∀ s, P s → Q s) : e.AllAcc Rd Wr Q := by
  induction e with
  | done a => exact hpq a h
  | @undefined _ _ cont ih => exact fun v => ih v (h v)
  | require_read_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_write_access sp cont ih => exact ⟨h.1, ih () h.2⟩
  | require_exec_access p cont ih => exact ih () h
  | _ => exact h.elim

section
variable [Host]

/-- **An instruction the symbolic executor steps is one machine step within its environment's regions**
(`stepOp_step1` with its accesses). -/
theorem stepOp_acc {env : Env} {w : Width} {op : Operation w} {p : Program} {k : Nat}
    (hdp : (.instr (.regular .W64 w op) :: p).IsInfixAt Host.prog k) {S S' : SState} {m : MachineData}
    (hwf : env.WFRo) (hm : Match env S m) (h : stepOp op S = some (S', .fall)) :
    step1Acc env.Rd env.Wr Host.exe ⟨m, Host.addrOf k⟩ (fun st ↦ Match env S' st.data) := by
  have hd := hdp.cons.1
  have hsucc := Host.addrOf_succ hd
  obtain ⟨n, hsize⟩ : ∃ n, Host.layout.size k = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (instr_size_pos hd)).symm⟩
  have hi : (Directive.interp (.instr (.regular .W64 w op)) m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩
      (fun s' => .done ⟨s', Host.addrOf (k + 1)⟩) (fun a s' => .done ⟨s', a⟩)).AllAcc env.Rd env.Wr
      (fun st => Match env S' st.data ∧ PcOk env .fall (Host.addrOf (k + 1)) st) :=
    stepOp_ok op S S' .fall m ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ hwf hm h nofun
  replace hi := allAcc_mono hi fun _ h ↦ h.1
  unfold step1Acc Executable.step
  dsimp only
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hd (by omega))]
  rw [hsucc, hsize] at hi
  simp only [Directives.interp, hsize]
  exact hi

end

end

end NativeRustcX64.Sym

namespace NativeRustcX64.Sym.Cfg

public section

/-- **The instruction at directive `i` is one machine step within its environment's regions**, the step computed
(`stepAt`). -/
theorem stepAt_acc [Host] {code : List Directive} {k : Nat} (hp : Placed code k) {i : Nat} {S S' : SState}
    (hs : stepAt code i S = some S') {env : Env} (hwf : env.WFRo) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    step1Acc env.Rd env.Wr Host.exe st (fun st' ↦ Match env S' st'.data) := by
  unfold stepAt at hs
  split at hs
  · rename_i w op hi
    split at hs
    · cases hs
      rename_i h
      have hdp : [Kraken.Directive.instr (.regular .W64 w op)].IsInfixAt Host.prog (k + i) :=
        List.isInfixAt_iff_getElem?.mpr fun j hj => by
          obtain rfl : j = 0 := by simpa using hj
          exact hp.1.getElem?_of hi rfl
      obtain ⟨d, pc⟩ := st
      have hpc : pc = Host.addrOf (k + i) := hpc
      subst hpc
      exact stepOp_acc hdp hwf hm h
    · cases hs
  · cases hs

end

end NativeRustcX64.Sym.Cfg

/-! ## The swap in `absorb` -/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open LeanVM.Parameters

@[expose] public section

/-- The swap's state with the flag's byte as its one region: its address is RAX plus RDI. -/
def swapS : SState :=
  init [1] [(.rax, .var 26), (.rdi, .var 27)] [] [] [(.bin .add .W64 (.var 26) (.var 27), 0, 0)]

theorem swapS_some : (stepAt ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code cX.i swapS).isSome = true := by
  decide +kernel

/-- The swap writes CL to the flag and keeps R14, the block's log. -/
theorem swapS_ok : ((stepAt ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code cX.i swapS).all fun S =>
    decide (S.mem = [⟨0, 0, 1, .reg .rcx⟩]) && decide (S.reg .r14 = some (.reg .r14))) = true := by
  decide +kernel

/-- CL of a clear flag is `0`. -/
theorem low_flag {b : Bool} (h : b = false) :
    low .W8 (BitVec.ofNat 64 (if b then (1 : UInt8) else 0).toNat) = low .W8 (BitVec.ofNat 64 0) := by
  subst h; rfl

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **The swap of the block's flag reads and writes the flag's byte alone** (ghost 29): one machine step from `cX` to
`cXs`, the byte `1` after it, every other byte of memory as it was, and the block's log (ghost 25) kept. -/
theorem cX_swap (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cX
      (PX rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    step1Acc (InRange (g 29) 1) (InRange (g 29) 1) Host.exe s0 fun s ↦
      (∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
        (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s (rtRel σ0.own) ∧
          g' 25 = g 25) ∧
        s.data.dmem.get? (g 29) = some 1 ∧ SameOutside s0.data.dmem s.data.dmem (InRange (g 29) 1) := by
  let env : Env := Env.ofMachine s0.data [(g 29, 1)] g
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → b = g 29 ∧ n = 1 :=
    fun r b n hb ↦ by
      have hb : (b, n) ∈ [(g 29, 1)] := List.mem_of_getElem? hb
      exact Prod.mk.inj (List.mem_singleton.mp hb)
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hA.wf.mapped 3 (g 29) 1 rfl, hA.wf.noWrap 3 (g 29) 1 rfl⟩, trivial⟩
    (List.pairwise_singleton _ _)).toWFRo
  have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
  rw [Env.base_eq (show (cX.envAt k g s0.data).regions[3]? = some (g 29, 1) from rfl)] at hal
  have hm : Match env swapS s0.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨hA.m.regs .rax (.var 26) rfl, hA.m.regs .rdi (.var 27) rfl, trivial⟩ trivial trivial ⟨hal, trivial⟩
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp swapS_some
  have hok := swapS_ok
  rw [hS'] at hok
  simp only [Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨hmem, hr14⟩ := hok
  -- the step's accesses are in the one region
  have hacc : step1Acc (InRange (g 29) 1) (InRange (g 29) 1) Host.exe s0 (fun s ↦ Match env S' s.data) :=
    Kraken.Effects.AllAcc.mono
      (fun q ⟨r, b, n, hb, i, hi, he⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := hreg r b n hb
        rw [he]; exact ProverAsm.Runtime.inRange_add hi)
      (fun q ⟨r, b, n, hb, _, i, hi, he⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := hreg r b n hb
        rw [he]; exact ProverAsm.Runtime.inRange_add hi)
      (stepAt_acc hp hS' hwf hA.pc hm)
  refine allAcc_mono (allAcc_conj (step1Acc_frame hacc) (cX_xchg hp h hS hA))
    fun s ⟨⟨g', hA'⟩, hm', hs⟩ ↦ ⟨⟨g', hA', ?_⟩, ?_, hs⟩
  · exact (hA'.m.regs .r14 (.var 25) rfl).symm.trans
      ((hm'.regs .r14 _ hr14).trans (hA.m.regs .r14 (.var 25) rfl))
  · have h3 := hm'.mem 0 (g 29) 1 rfl 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h3
    rw [h3]
    unfold memByte
    rw [show findWrite 0 0 S'.mem = some (.reg .rcx, 0) by rw [hmem]; rfl]
    show some (byteOf (s0.data.regs.get64 .rcx) 0) = some 1
    rw [show s0.data.regs.get64 .rcx = g 28 from hA.m.regs .rcx (.var 28) rfl]
    obtain ⟨-, -, -, -, -, hlow⟩ := hA.p
    have h8 : (g 28).toNat % 256 = 1 := by
      have := congrArg BitVec.toNat hlow
      simpa [low, Width.bits, BitVec.toNat_setWidth] using this
    congr 1
    simp only [byteOf, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
    apply UInt8.toNat.inj
    rw [UInt8.toNat_ofNat]
    simpa using h8

/-- **After the swap of a clear flag** the machine is at `cS` (`cXs_step`), the panic of a set flag not taken. -/
theorem cXs_clear (hp : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k)
    (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cXs
      (PXs rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own))
    (hd : done (g 27).toNat = false) :
    Eventually (step1 Host.exe) (fun s ↦ ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g' s (rtRel σ0.own)) s0 := by
  have hrt := apre_rt h
  obtain ⟨hlow, h27, hPS⟩ := hA.p
  -- `test cl, cl` finds zero
  have e : (low .W8 (BitVec.ofNat 64 0) == low .W8 (BitVec.ofNat 64 0)) = true := by decide
  have hz : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 48) (g 48)) (BitVec.ofNat 64 0) = true :=
    (flag_test _).trans ((congrArg (· == low .W8 (BitVec.ofNat 64 0)) (hlow.trans (low_flag hd))).trans e)
  refine At2.walk hp hA (cuts := cuts)
    (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) wXs ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun s ⟨_, hc, _⟩ ↦ ?_, fun s ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · have hc1 := hc.1
    change (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 48) (g 48)) (BitVec.ofNat 64 0)) = true at hc1
    rw [hz] at hc1
    exact absurd hc1 (by decide)
  obtain ⟨hd', h24f, hdf, hsh, hbl, hon, hkx⟩ := hPS (by rw [← h27]; exact hd)
  have hso : SameOutside s0.data.dmem s.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eS_ww
  have hk : Kept s0.data.dmem s.data.dmem := hm.kept_ro hA.wf
  refine .done _ ⟨_, hA.nextF (B := cS) hm hpc (k0 := 18) (σ := []) (p := 3) (lim := limF) eS_ok
    (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) eS_cov h)) .inr) ?_⟩
  rw [show gOf [] (cXs.envAt k g s0.data) = g from funext fun _ => rfl]
  exact ⟨hd', h24f, (df_leaf hm).trans hdf, hsh, hbl, hon.of_same hrt hso hk (once_off h) rfl,
    fun a ha hm0 => (hso a (xa_off h (xn_xa ha))).trans (hkx a ha hm0)⟩

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PO)
open ProverAsm.Commit.X64.Finish (AtF)

@[expose] public section

/-! ## The swap in a sink call -/

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m : MachineData}

/-- **Right after the claim's `xchgb` on a clear flag at `A`**, from the state `s`, in a call entered at `m`: `absorb`
is at `cXs`, CL holds the old flag `0`, the flag is `1`, every other byte of memory is as at `s`, and the machine goes
on to `cS`, without the panic of a flag already set. -/
def AfterSwap (rt : Runtime) (S : Nat) (σ0 : RtState) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (fp : Option (BitVec 64 × Nat)) (done : Nat → Bool) (first : Nat) (xs : List K) (ka : Nat) (m : MachineData)
    (A : BitVec 64) (s s' : MachineState) : Prop :=
  (∃ m1, Sink.Tail m m1 ∧ ∃ g, AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cXs
    (Absorb.PXs rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s' (rtRel σ0.own)) ∧
  low .W8 (s'.data.regs.get64 .rcx) = low .W8 (BitVec.ofNat 64 0) ∧
  s'.data.dmem.get? A = some 1 ∧ SameOutside s.data.dmem s'.data.dmem (InRange A 1) ∧
  Eventually (step1 Host.exe) (fun s2 ↦ ∃ m1, Sink.Tail m m1 ∧ ∃ g,
    AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cS
      (Absorb.PS rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s2 (rtRel σ0.own)) s'

/-- The byte that the `xchgb` accesses (ghost 29): the flag of the block's index, at the flags' pointer in memory. -/
theorem cX_flag {ka : Nat} {m1 : MachineData} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtF ka m1 Absorb.fsz σ0 S (Xa m1 st np up ups fp) Absorb.cX
      (Absorb.PX rt S σ0 m1 (Xa m1 st np up ups fp) (Xn m1 st np up ups) st fp done first xs) g s (rtRel σ0.own)) :
    g 29 = flagsPtr (reg m1 .rdi) s.data.dmem + BitVec.ofNat 64 (g 27).toNat ∧
      (g 27).toNat = first / 2 ^ (g 25).toNat := by
  obtain ⟨-, hidx, -, hu288, -⟩ := hA.p
  have hptr : flagsPtr (reg m1 .rdi) s.data.dmem = g 26 := by
    show BitVec.ofNat 64 (wordOf s.data.dmem (off (reg m1 .rdi) 288) 8) = _
    rw [wordOf_of_usizeAt hu288, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, hidx.trans (Nat.shiftRight_eq_div_pow _ _)⟩
  have hal := hA.m.aliases (.bin .add .W64 (.var 26) (.var 27)) 3 0 rfl
  rw [Env.base_eq (show (Absorb.cX.envAt ka g s.data).regions[3]? = some (g 29, 1) from rfl),
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero] at hal
  rw [← hal, hptr]
  show BinOp.apply .add .W64 (g 26) (g 27) = _
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The claim's `xchgb` is one step that reads and writes the block's flag alone** (`AfterSwap`), the block not done:
the builder at `p`, blocks of `2 ^ b` rows. -/
theorem claim_swap_at {ka : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpre : ∀ m1, Sink.Tail m m1 → AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m1) (hS : Absorb.fsz ≤ S)
    {p : BitVec 64} (hp : word m.dmem (reg m .rdi) = p) {b : Nat}
    (hb : ∀ g, Absorb.Shape st xs g → Absorb.Block st first g → (g 25).toNat = b)
    (hd : done (first / 2 ^ b) = false) {s : MachineState}
    (hs : ClaimAt rt S σ0 st np up ups fp done first xs ka m s) :
    step1Acc (InRange (flagsPtr p s.data.dmem + BitVec.ofNat 64 (first / 2 ^ b)) 1)
      (InRange (flagsPtr p s.data.dmem + BitVec.ofNat 64 (first / 2 ^ b)) 1) Host.exe s
      (AfterSwap rt S σ0 st np up ups fp done first xs ka m
        (flagsPtr p s.data.dmem + BitVec.ofNat 64 (first / 2 ^ b)) s) := by
  obtain ⟨m1, ht, g, hA⟩ := hs
  have h25 : (g 25).toNat = b := hb g hA.p.1.2.1 hA.p.1.2.2.1
  obtain ⟨h29, h27⟩ := cX_flag hA
  rw [h27, h25, ht.2.2.1, hp] at h29
  rw [← h29]
  refine allAcc_mono (Absorb.cX_swap hpa (hpre m1 ht) hS hA) fun s' ⟨⟨g', hA', hg⟩, h1, h2⟩ ↦ ?_
  have h27' : (g' 27).toNat = first / 2 ^ b := by
    rw [hA'.p.2.1, hg, h25, Nat.shiftRight_eq_div_pow]
  have hd' : done (g' 27).toNat = false := by rw [h27']; exact hd
  have hrcx : s'.data.regs.get64 .rcx = g' 48 := hA'.m.regs .rcx (.var 48) rfl
  exact ⟨⟨m1, ht, g', hA'⟩, by rw [hrcx]; exact hA'.p.1.trans (Absorb.low_flag hd'), h1, h2,
    (Absorb.cXs_clear hpa (hpre m1 ht) hS hA' hd').monoR fun _ h ↦ ⟨m1, ht, h⟩⟩

end

/-! ## The model's claim step -/

section
variable {cx : Ctx} {p base units : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {lh : LeafHasher}
  {tabs : List (BitVec 64 × List UInt8)} {Arena Free : BitVec 64 → Prop} {first0 wt : Nat} {a : BitVec 64}
  {M M' : DataMem} {s : DataMem × (Claim → MLoc)}

/-- The builder's nodes and counters are off `Free`. -/
theorem free_of_inv {d : DataMem} (hi : MerkleInv p base units uptr N cut lh tabs Arena Free d) :
    ∀ q, InBuilder base uptr N cut q → ¬ Free q :=
  fun q hq ↦ (hi.1 q (.inr (.inr (.inr (.inl hq))))).2.1

/-- **The call's block is at its first step in the model after the allocation**: memory `M` represents `s`, and the
job's precondition holds of `M` for the block from row `f`. -/
theorem samePRep_start (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i))
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) {wt' f : Nat} {blk : Nat → List K} {xs : List K}
    (hp : MerklePre cx p base uptr N cut Arena Free wt' blk f xs M) (c : Claim) (t : Nat) :
    ∃ d0 x, RepP cx p base uptr N cut d0 Arena Free first0 (liftStep c (pstep cx p Arena (fun _ ↦ a) t) s) x ∧
      AtStart (x.2 (f / 2 ^ cx.sh.b)) := by
  obtain ⟨⟨hi, d0, x, hR, -⟩, d, hd, -, ha⟩ := h
  -- the precondition holds of the model's memory
  have hp1 : MerklePreP cx p base uptr N cut Arena Free wt' blk f xs s.1 :=
    merklePreP_same hL (free_of_inv hi) hd (merklePreP_congr (units := units) (tabs := tabs) hL
      (fun q hq ↦ ha q (hq.imp id heapAt_merkleHeap.mpr)) (merklePreP_iff.mpr (.inl hp)))
  obtain ⟨-, d1, y, hRy, hy, -⟩ := hp1
  have hRs : RepP cx p base uptr N cut d0 Arena Free first0 (s.1, s.2) x := hR
  refine ⟨d0, x, ?_, (atStart_detP hL hRy hRs (lt_of_atStartP hRy hy)).mp hy⟩
  rcases hR with hR | hR
  · rcases rep_pstep hfa c t hR with h | h
    · exact .inr h.2.2.2
    · rw [h.2]; exact .inl hR
  · rw [pub_pstep hL _ c t hR]; exact .inr hR

/-- **The flag set is the model's claim step.** Memory `M` represents `s`, the flags allocated, and in the model the
task `t` is at its first step; the claim `c` of the window from task `first0` has it. Memory `M'` has flag `t` set and
every other byte of `M`. Then `M'` represents the model's state after `c`'s step of `t`: with the flags allocated the
step writes the flag alone, and the claim holds the task. -/
theorem samePRep_claim (hL : Layout p base uptr N cut Arena Free)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, Arena (a + BitVec.ofNat 64 i)) (hw0 : 0 < wt) (hw : wt ∣ first0)
    (h : samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M s) (ho : OnceDone p M) {c : Claim} {t : Nat} (hc : t ∈ Ctx.claimBlocks first0 c)
    (hcw : c.stop ≤ wt) {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx p base uptr N cut d0 Arena Free f0 s x) (hst : AtStart (x.2 t))
    (hone : M'.get? (flagsPtr p M + BitVec.ofNat 64 t) = some 1)
    (hk : SameOutside M M' (InRange (flagsPtr p M + BitVec.ofNat 64 t) 1)) :
    samePRep cx p base units uptr N cut lh tabs Arena Free first0 wt (merkleJ p base units uptr N cut tabs)
      (merkleHeap p) M' (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s) := by
  obtain ⟨hQ, d, hd, hO, ha⟩ := h
  obtain ⟨o, pe, -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := M) (d' := d)
    fun i hi ↦ (ha _ (.inl (merkleJ_hdr ⟨i, hi, rfl⟩))).symm
  have hod : OnceDone p d := o.mpr ho
  have hos : OnceDone p s.1 := hd.once_iff.mp hod
  have hG : t < cx.G0 := lt_of_atStartP hR hst
  have hlen := len_of_onceP hL hR hos
  have hgood : FlagsIn p Arena d ∧ flagsLen p d = cx.G0 := ⟨(hd.flagsIn hod).mpr hlen.1, hd.len_eq.trans hlen.2⟩
  -- the model's step sets the flag
  have hnone : s.2 c t = none := by
    cases hcv : s.2 c t with
    | none => rfl
    | some pc =>
      obtain ⟨-, hx, hn⟩ := (repP_run hR).1.1 c t pc hcv
      exact absurd (hx ▸ hst) hn
  have hbyte : flagByte p s.1 t = 0 := by
    unfold flagByte
    rw [flag_of_onceP hL hR hos hG]
    simp [OutFlags, hst]
  have hskip : ¬ Skip cx p Arena s.1 t := by
    rintro (h | ⟨-, h | h⟩)
    · omega
    · exact h hbyte
    · exact h hlen
  have he : (liftStep c (cstep cx p base uptr N cut Arena (fun _ ↦ a) c t) s).1 = setFlag p s.1 t :=
    (congrArg Prod.fst (cstep_claim (s := (s.1, s.2 c)) hnone hskip)).trans (by
      show claimMem cx p (fun _ ↦ a) s.1 t = _
      unfold claimMem; rw [ite_eq_left hos])
  -- the run invariant
  have hf : cstep cx p base uptr N cut Arena (fun _ ↦ a) c t ∈
      pSteps cx p base uptr N cut Arena (fun _ ↦ a) first0 c := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    exact List.mem_flatMap.mpr ⟨i, hi, List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by decide, rfl⟩)⟩
  obtain ⟨hi', t', ht', d1, y, y', -, hout, hR', h1', hy⟩ := mqP_next hL (free_of_inv hQ.1) hfa hf hQ
  have hin : t' / wt = first0 / wt := by
    obtain ⟨i, -, hi2, rfl⟩ := mem_claimBlocks ht'
    exact div_window hw0 hw (by omega) (by omega)
  refine ⟨⟨hi', d1, y', hR', fun β hβ ↦ ?_, h1'⟩, setFlag p d t, ?_, hO, fun q hb ↦ ?_⟩
  · rw [hy β fun e ↦ hβ (by rw [e]; exact hin)]
    exact hout β hβ
  · rw [he]; exact (setFlag_same hL hd hod hgood hG).1
  -- the header is off the flag, so the heap is the same block
  have hA : Arena (flagsPtr p M + BitVec.ofNat 64 t) := by
    rw [← pe]; exact hgood.1.2 t (by rw [hgood.2]; exact hG)
  obtain ⟨o', p', l', -⟩ := hdr_words (cx := cx) (p := p) (Arena := Arena) (d := M) (d' := M') fun i hi ↦
    hk _ fun hr ↦ (hL.hdr i hi).2.1 (by rw [eq_of_sub_lt_one hr]; exact hA)
  have hH : merkleHeap p M' = merkleHeap p M := by
    unfold merkleHeap
    rw [ite_eq_left (show wordOf M' (p + BitVec.ofNat 64 mbOnce) 4 = 0 from o'.mpr ho),
      ite_eq_left (show wordOf M (p + BitVec.ofNat 64 mbOnce) 4 = 0 from ho), p', l']
  rw [setFlag_get, pe]
  by_cases hq : (q - (flagsPtr p M + BitVec.ofNat 64 t)).toNat < 1
  · rw [ite_eq_left hq, eq_of_sub_lt_one hq]; exact hone
  · rw [ite_eq_right hq]
    refine (hk q hq).trans (ha q ?_)
    unfold JobByte at hb ⊢
    rwa [← hH]

/-- **A claim of a window's dispatch has the block of each of its calls**: `ClaimOf` for the window's `wt` blocks from
task `first0`, the call for the claim's task `i`. -/
theorem claim_owns {T i first b : Nat} {c : Claim} (hcl : ClaimOf T wt c) (h1 : c.start ≤ i) (h2 : i < c.stop)
    (hf : first = first0 * 2 ^ b + i * 2 ^ b) : first / 2 ^ b ∈ Ctx.claimBlocks first0 c ∧ c.stop ≤ wt := by
  rw [hf, ← Nat.add_mul, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  exact ⟨List.mem_map.mpr ⟨i, List.mem_range'_1.mpr ⟨h1, by omega⟩, rfl⟩, hcl.2.1⟩

end

/-! ## The call with the read bytes in its job -/

section
variable [Host] {rt : Runtime} {S Ss : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {lanes : Nat} {pin : JPins} {cx : Ctx}

/-- **`claim_owns` for `transform`'s call at the window `w`** (`keepArgs`), whose block log is `cx.sh.b`
(`KeepCtx.hb`): what `SinkCodeSteps.start` gives of the claim `c` and its task `i` gives the premises of
`claim_swap_rep`. -/
theorem claim_owns_read (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {w i first : Nat} {buf : BitVec 64} {c : Claim}
    (hcl : ClaimOf T ((keepArgs m0 msg pin.b w buf).windowRows / 2 ^ cx.sh.b) c) (h1 : c.start ≤ i) (h2 : i < c.stop)
    (hf : first = (keepArgs m0 msg pin.b w buf).firstRow + i * 2 ^ cx.sh.b) :
    first / 2 ^ cx.sh.b ∈ Ctx.claimBlocks (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c ∧
      c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
  have hbb : cx.sh.b + pin.b ≤ cx.sh.h := by rw [hcx.hb, hcx.hh]; exact (b_of_pin h hps).2
  have hwr : 2 ^ (codeLogOf m0 - pin.b) = 2 ^ (cx.sh.h - cx.sh.b - pin.b) * 2 ^ cx.sh.b := by
    rw [← hcx.hh, ← Nat.pow_add]; congr 1; omega
  have e : (keepArgs m0 msg pin.b w buf).windowRows / 2 ^ cx.sh.b = 2 ^ (cx.sh.h - cx.sh.b - pin.b) := by
    show 2 ^ (codeLogOf m0 - pin.b) / 2 ^ cx.sh.b = _
    rw [hwr, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [e] at hcl
  refine claim_owns hcl h1 h2 (hf.trans ?_)
  show 2 ^ (codeLogOf m0 - pin.b) * (w - 1) + _ = _
  rw [hwr, Nat.mul_right_comm]

/-- The call's rows are one block of the builder's rows, for the configuration `x` that memory represents. -/
theorem rowBlock_read (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    (hcx : KeepCtx cx T lanes m0 msg) {p' np' : BitVec 64} {uptr : Nat → BitVec 64} {N cut f0 first : Nat}
    {Arena Free : BitVec 64 → Prop} {d0 : DataMem} {M : DataMem × (Claim → MLoc)} {x : MerkleConf} {xs : List K}
    (hRep : Rep cx p' np' uptr N cut d0 Arena Free f0 M x) (hxs : xs = keepBlk T m0 msg first) :
    0 < x.1.leaves.rowBytes ∧ 8 * xs.length = 2 ^ cx.sh.b * x.1.leaves.rowBytes := by
  have hrb : x.1.leaves.rowBytes = 8 * rwOf m0 := by
    obtain ⟨B0, C, B, φ, hrun⟩ := hRep.2.2.2.2.2
    rw [hrun.inv.leaves, hcx.hlh]
    rfl
  have hxs : xs.length = 2 ^ keepLog T m0 * rwOf m0 := by
    rw [hxs]; simp [keepBlk, blockRows]
  refine ⟨?_, by rw [hxs, hrb, hcx.hb, Nat.mul_left_comm]⟩
  obtain ⟨-, -, -, h8, -⟩ := plan_vals h
  omega

/-- A block at its first step in the memory at the call's entry is not done there (`flagsDone`). -/
theorem done_of_start (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {d d0 : DataMem} {f0 t : Nat}
    {ls : Claim → MLoc} {x : MerkleConf}
    (hRep : Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) f0 (d, ls) x) (hst : AtStart (x.2 t)) :
    flagsDone (frameAt m0 1344) d t = false := by
  unfold flagsDone
  rw [decide_eq_false_iff_not]
  refine fun ⟨ho, _, hne⟩ ↦ hne ?_
  have e : d.get? (flagsPtr (frameAt m0 1344) d + BitVec.ofNat 64 t) = OutFlags x.2 t :=
    flag_of_onceP (layout_of_pin h hS hps) (.inl hRep) ho (lt_of_atStart hRep hst)
  unfold flagByte
  rw [e]
  simp [OutFlags, hst]

/-- **The memory after the claim's `xchgb` represents the model's state after the claim step.** At `s` memory
represents `s1` (`ClaimRep`), in which the task `t` is at its first step; memory `M'` has the block's flag set and
every other byte of `s`. `hc` and `hcw` say that the claim `c` of the window `w` has the block: the model lets a claim
hold only its own blocks. `claim_owns_read` gives them. -/
theorem claim_swap_rep (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i)) {w t : Nat}
    {s1 : DataMem × (Claim → MLoc)} {s : MachineState} (hs : ClaimRep cx σ0 T sc lanes m0 pin w s1 t s)
    {d0 : DataMem} {f0 : Nat} {x : MerkleConf}
    (hR : RepP cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
      (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) f0 s1 x) (hst : AtStart (x.2 t)) {c : Claim}
    (hc : t ∈ Ctx.claimBlocks (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c)
    (hcw : c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b)) {M' : DataMem}
    (hone : M'.get? (flagsPtr (frameAt m0 1344) s.data.dmem + BitVec.ofNat 64 t) = some 1)
    (hk : SameOutside s.data.dmem M' (InRange (flagsPtr (frameAt m0 1344) s.data.dmem + BitVec.ofNat 64 t) 1)) :
    readPRep cx σ0 T sc lanes m0 pin w M' (liftStep c (cstep cx (frameAt m0 1344) pin.np
      (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut (keepArena σ0 T sc lanes m0 pin)
      (fun _ ↦ a) c t) s1) :=
  samePRep_claim (layout_of_pin h hS hps) hfa (Nat.two_pow_pos _) (Nat.dvd_mul_right _ _) hs.1 hs.2.1 hc hcw hR hst
    hone hk

/-- **One sink call from its entry through its claim's `xchgb`**, from the premises of `claim_cont_read`, no other
call's step before the `xchgb`. `s1` is the model's state after the allocation for the call's block `t`, `s2` the one
after the claim step of `t`. The run is `claim_cont_read`'s. In each state `s` where it gets to the `xchgb`:

- `ClaimRep`: memory represents `s1`; and the block's flag, the byte `A s`, is clear;
- the `xchgb` is one step that reads and writes `A s` alone, after which `AfterSwap` holds: the old flag `0` in CL, the
  flag `1`, the rest of memory kept, no panic;
- if the claim `c` has the block, memory after it represents `s2` (`claim_swap_rep`). -/
theorem claim_swap_read {kc ka ki kf Sc : Nat}
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Whir.Closure0Closure0.code kc)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure0.code ki)
    (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleProgressClosure02.code kf)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) (hR : ReadImage m0) {σp : RtState}
    {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell lanes sc m0 pin σp dp)
    (hcx : KeepCtx cx T lanes m0 msg) {a : BitVec 64}
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc lanes m0 pin (a + BitVec.ofNat 64 i))
    (hb : rt.budget ≤ Sc) (hSs : OnceInit.initStack Sc + Absorb.fsz ≤ Ss) {w : Nat} {σ σ₀ : RtState} {k first : Nat}
    {xs : List K} {m : MachineData}
    (hpre : Sink.SinkCallPre rt Ss (keepSink m0) (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) σ k first xs m)
    (hsees : SinkSees rt Ss (readJob cx σ0 T sc lanes m0 msg pin a) (readJ m0 lanes pin)
      (merkleHeap (frameAt m0 1344)) xs σ₀ m m.dmem)
    (hlive : ∀ r ∈ (pinRegions lanes m0 pin).tail, r ∈ σ₀.live)
    {s0 : DataMem × (Claim → MLoc)} (hM : readPRep cx σ0 T sc lanes m0 pin w m.dmem s0) (c : Claim)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, callRd Ss m q → Rd q) (hWr : ∀ q, callWr Ss m q → Wr q) :
    ∃ d0 x, Rep cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut d0
        (keepArena σ0 T sc lanes m0 pin) (keepFree T sc) 0 (m.dmem, canonLs x.2) x ∧
      AtStart (x.2 (first / 2 ^ cx.sh.b)) ∧
      let p := frameAt m0 1344
      let t := first / 2 ^ cx.sh.b
      let s1 := liftStep c (pstep cx p (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) t) s0
      let s2 := liftStep c (cstep cx p pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 lanes m0).cut
        (keepArena σ0 T sc lanes m0 pin) (fun _ ↦ a) c t) s1
      let A := fun s : MachineState ↦ flagsPtr p s.data.dmem + BitVec.ofNat 64 t
      let AtX := fun s : MachineState ↦
        ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka m s ∧
          ClaimRep cx σ0 T sc lanes m0 pin w s1 t s ∧ s.data.dmem.get? (A s) = some 0 ∧
          step1In Host.exe (InRange (A s) 1) (InRange (A s) 1) s fun s' ↦
            AfterSwap rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka m (A s)
                s s' ∧
              (t ∈ Ctx.claimBlocks (2 ^ (cx.sh.h - cx.sh.b - pin.b) * (w - 1)) c →
                c.stop ≤ 2 ^ (cx.sh.h - cx.sh.b - pin.b) → readPRep cx σ0 T sc lanes m0 pin w s'.data.dmem s2)
      let Cut := fun s : MachineState ↦
        ClaimCut rt Ss Sc σ₀ x.1 pin.np pin.up pin.ups (flagsOf p m.dmem) (flagsDone p m.dmem) first xs ka ki m s ∧
          KeptCut p Ss σ₀ m s.data.dmem ∧ readPRep cx σ0 T sc lanes m0 pin w s.data.dmem s1
      (OnceDone p m.dmem → s1 = s0) ∧
        Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ (OnceDone p m.dmem ∧ AtX s) ∨
          (¬ OnceDone p m.dmem ∧ OnceCallIn Host.exe (rt.at σ₀) Rd Wr s fun s' ↦ AtStop s' ∨
            (Cut s' ∧ Eventually (step1In Host.exe Rd Wr) (fun s ↦ AtStop s ∨ AtX s) s')))
          ⟨m, (keepSink m0).entry⟩ := by
  have hpre' := sinkCallPre_sees hpre hsees
  have hI := claimImage_of_read h hR hpre' hlive
  obtain ⟨d0, x, hRep, hst, hA⟩ := apreW_of_sinkCall h hS hps hcx (sinkCallPre_keep hpre') hI
  have hrdi : reg m .rdi = frameAt m0 296 := hpre'.2.1
  have hword : word m.dmem (reg m .rdi) = frameAt m0 1344 := by rw [hrdi]; exact hI.env
  have hfsz : Absorb.fsz ≤ Ss := Nat.le_trans (Nat.le_add_left _ _) hSs
  -- the block is at its first step in the model's state after the allocation
  obtain ⟨d1, y, hRy, hy⟩ := samePRep_start (layout_of_pin h hS hps) hfa hM hpre.2.2.2.2.2.2.1 c
    (first / 2 ^ cx.sh.b)
  obtain ⟨h0, hlen⟩ := rowBlock_read h hcx hRep hpre.2.2.2.2.2.2.1.1
  -- the `xchgb`, from each state of the run at it
  have hswap := fun s (hs : ClaimAt rt Ss σ₀ x.1 pin.np pin.up pin.ups (flagsOf (frameAt m0 1344) m.dmem)
      (flagsDone (frameAt m0 1344) m.dmem) first xs ka m s) ↦
    claim_swap_at hpa hA hfsz hword (fun _ hsh hbl ↦ blockLog_of hsh hbl h0 hlen) (done_of_start h hS hps hRep hst) hs
  refine ⟨d0, x, hRep, hst, fun ho ↦ samePRep_warm (J := readJ m0 lanes pin) readJ_header hM ho _ c _, ?_⟩
  by_cases ho : OnceDone (frameAt m0 1344) m.dmem
  · refine (claim_warm_rep hpc hpa h hS hR hps hcx hfsz hpre hsees hlive hRep hA hM c ho hRd hWr).2.monoR
      fun s hs ↦ hs.imp_right fun ⟨hs, hr⟩ ↦ .inl ⟨ho, hs, hr, hr.2.2.2.2 d1 _ y hRy hy, ?_⟩
    exact step1Acc_iff.mp (allAcc_mono (hswap s hs) fun s' hs' ↦ ⟨hs', fun hc hcw ↦
      claim_swap_rep h hS hps hfa hr hRy hy hc hcw hs'.2.2.1 hs'.2.2.2.1⟩)
  refine (claim_cold_once (rt := rt.at σ₀) hpc (hpc.label (j := 0) rfl) hpa hpi hpf hpre'.1.1
    (by rw [hrdi]; exact hI.envm) (by rw [hrdi]; exact noWrap_slot h (by decide) (by decide)) hA hb rfl hSs
    (by rw [hword]; exact ho) hRd hWr).monoR fun s hs ↦ ?_
  refine hs.imp_right fun hs ↦ .inr ⟨ho, Absorb.onceCallIn_mono (fun _ h ↦ h) (fun _ h ↦ h) (fun s' hs' ↦ ?_) hs⟩
  refine hs'.imp_right fun ⟨hc, hk⟩ ↦ ?_
  rw [hword] at hk
  obtain ⟨-, h2, -⟩ := claimCut_pstep h hS hps hcx hfa ⟨hrdi, hI.env⟩ hpre' rfl hA hM hc hk c
  refine ⟨⟨hc, hk, h2⟩, (claim_cold_rep hpa hpi h hS hR hps hcx hSs hpre hsees hlive hRep hA hc h2 hRd hWr).monoR
    fun s hs ↦ hs.imp_right fun ⟨hs, hr⟩ ↦ ⟨hs, hr, hr.2.2.2.2 d1 _ y hRy hy, ?_⟩⟩
  exact step1Acc_iff.mp (allAcc_mono (hswap s hs) fun s' hs' ↦ ⟨hs', fun hc hcw ↦
    claim_swap_rep h hS hps hfa hr hRy hy hc hcw hs'.2.2.1 hs'.2.2.2.1⟩)

end

end

#guard_axioms NativeRustcX64.Sym.Cfg.stepAt_acc
#guard_axioms Absorb.cX_swap
#guard_axioms Absorb.cXs_clear
#guard_axioms claim_swap_at
#guard_axioms samePRep_start
#guard_axioms samePRep_claim
#guard_axioms claim_owns_read
#guard_axioms claim_swap_rep
#guard_axioms claim_swap_read

end ProverAsm.Commit.X64.Keep
