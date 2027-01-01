import ProverX64V3Clmul.Runtime.Threads.Pool.Position
import ProverX64V3Clmul.Runtime.Threads.Pool.Park
import ProverX64V3Clmul.Runtime.Threads.Start.Statement
import ProverX64V3Clmul.Runtime.Threads.Start.LibCall
import ProverX64V3Clmul.Runtime.Threads.Pool.Joins
import ProverX64V3Clmul.Runtime.Threads.Pool.Foot

/-!
# A worker off its loop: its start and its parking (threads, step 2, POOL-SPLIT part 6)

`WorkerHyp.off` (`Pool/Position.lean`) asks, from the worker's start and from each parking (69), until it stands again
at 55, 66 or 195 and while it reaches no stop entry, that its steps keep the pool's two words and that it comes back
with the loop's RSP and the pool in R14. This file states what those paths start from:

- `ParkAt`: the worker at the parking (69) with the loop's registers and frame words: RSP `sp`, R14 the pool, RBX
  `syscall`'s address and RBP `__errno_location`'s (the GOT loads at 48, 49), R13 the generation remembered at
  `64(%rsp)` (`movq %r13, 64(%rsp)` at the spin's head, 57), `16(%rsp)` the address of `CURRENT`, `56(%rsp)` three
  times the worker's number (the index of its record in the pool's array), the direction flag clear. The pool's
  owner carries these through `WPos`; `worker_off` takes `ParkAt` at each parking;
- `ParkBackAt`: what the parking path gives back (POOL-SPLIT (c), PoolJoins' `ParkBack`): back at 66 or 195 R13 is
  the remembered generation, and at 195 R12 differs from it, R12 a generation value read on the view on the way;
  the path buffers no store to the generation;
- `StartOff`: the start's conclusion (`Start/Statement.lean`'s `StartSafeAt` with `F := WordByte p`) from the
  moment `n_s` the worker stands at `thread_start`'s entry, its loop RSP `sp0 − 376`, and no step of the worker
  before `n_s`.

The proofs (`worker_off`, `park_back_r13`, `off_foot`) are not written yet: see the handoff in the scratch directory
(`POOLOFF-HANDOFF.md`). The walks are `Pool/Park.lean`'s.
-/

namespace ProverAsm.Threads.Pool

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64 ProverX64V3Clmul.Pool

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **The worker at the parking** (69) of the loop at `k`, its state `st` on its view `d`: the loop's RSP `sp`, the
pool `p` in R14, RBX and RBP the addresses of `syscall` and `__errno_location`, R13 the word at `64(%rsp)`, the
address `cura` of `CURRENT` at `16(%rsp)` and `q56` (three times its number) at `56(%rsp)`, the direction flag clear. -/
def ParkAt (k : Nat) (sp p cura q56 : BitVec 64) (st : MachineState) (d : DataMem) : Prop :=
  st.pc = Host.addrOf (k + 69) ∧ rspOf st.data = sp ∧ reg st.data .r14 = p ∧
    reg st.data .rbx = (Kraken.label! "syscall").toBitVec ∧
    reg st.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧
    WordAt d (sp + 64#64) 8 (reg st.data .r13).toNat ∧ WordAt d (sp + 16#64) 8 cura.toNat ∧
    WordAt d (sp + 56#64) 8 q56.toNat ∧ st.data.df = false

/-- **What the parking path gives back**, from the parking at `n₀` (the thread `t₀` there, the parking's data `f`)
up to `m`, no stop entry and no way back on the way: its steps buffer no store to the generation; back at `m + 1`
(at 66 or 195) the worker runs with the loop's RSP, the pool in R14, RBX and RBP the addresses of `syscall` and
`__errno_location`, the direction flag clear, R13 as at `n₀`, and on its view the frame words `16(%rsp)` (`f.cura`),
`56(%rsp)` (`f.q56`) and `64(%rsp)` (R13 at `n₀`); at 195 R12 differs from R13 and is the generation as read on the
view at some `l` in `[n₀, m]`. -/
def ParkBackAt (k : Nat) (r : Run (arch lib Call Spawn)) (f : PF) (i n₀ : Nat) (t₀ : Thr MachineState)
    (m : Nat) : Prop :=
  (Lift.IS r i m → ∀ e ∈ ((r.s (m + 1)).buf i).flatten, e ∈ ((r.s m).buf i).flatten ∨ ∀ y ∈ e.bytes, ¬ InRange f.p 8 y.1) ∧
  (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = f.sp ∧
    reg t.st.data .r14 = f.p ∧ reg t.st.data .rbx = (Kraken.label! "syscall").toBitVec ∧
    reg t.st.data .rbp = (Kraken.label! "__errno_location").toBitVec ∧ t.st.data.df = false ∧
    reg t.st.data .r13 = reg t₀.st.data .r13 ∧
    WordAt ((r.s (m + 1)).view (arch lib Call Spawn) i) (f.sp + 16#64) 8 f.cura.toNat ∧
    WordAt ((r.s (m + 1)).view (arch lib Call Spawn) i) (f.sp + 56#64) 8 f.q56.toNat ∧
    WordAt ((r.s (m + 1)).view (arch lib Call Spawn) i) (f.sp + 64#64) 8 (reg t₀.st.data .r13).toNat ∧
    (t.st.pc = Host.addrOf (k + 195) → reg t.st.data .r12 ≠ reg t.st.data .r13 ∧
      ∃ l, n₀ ≤ l ∧ l ≤ m ∧
        reg t.st.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) f.p 8)))

/-- **The worker's start** (`StartSafeAt`'s conclusion for the pool's words): thread `i` takes no step before
`n_s`, stands there at `thread_start`'s entry with RSP `sp0` (its loop's RSP `sp0 − 376`), and from `n_s` its start is
safe up to every later moment, keeping the pool's two words. -/
def StartOff (r : Run (arch lib Call Spawn)) (p : BitVec 64) (i : Nat) (sp0 tb wp t : BitVec 64) (x0 num : Nat)
    (n_s : Nat) : Prop :=
  (∀ m < n_s, ¬ Lift.IS r i m) ∧ ∀ M, n_s ≤ M → Start.StartSafeAt r i n_s (WordByte p) sp0 tb p wp t x0 num M

/-! ## Steps of the parking path in the thread model -/

/-- **No step at the `ud2`** (283, the count's overflow): its semantics is undefined. -/
theorem no_step_283 {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {s : MachineState}
    (hpc : s.pc = Host.addrOf (k + 283))
    {P : MachineState → List (Std.Rco Kraken.AddressBound) → List (Std.Rco Kraken.AddressBound) → Prop} :
    ¬ stepS Host.exe s P := by
  obtain ⟨m, pc⟩ := s
  simp only at hpc
  subst hpc
  intro h
  have hk := Sym.Cfg.placed_infix hp (i := 283) (by decide +kernel : Closure0Closure1Closure12.code[283]? =
    some (.instr (.regular .W64 .W64 .ud2)))
  have hz : 0 < Host.layout.size (k + 283) := by
    unfold Kraken.Layout.size
    rw [hk.cons.1]
    exact Host.layout.instrSize_pos _
  unfold stepS Executable.step at h
  rw [show Host.exe = Host.prog.toExecutable from rfl,
    Directives.interp_directivesAtAddress_of_zeroSizePrefix (p := Host.prog)
      (Host.directivesAtAddress_addrOf hk.cons.1 hz)] at h
  simp only [Directives.interp, Directive.interp] at h
  exact h

/-- **A confined step is a step within equality on the view.** -/
theorem stepAt_eq {tb : BitVec 64} {Lg : G → Prop} {Rd Wr F : BitVec 64 → Prop} {wl : List (BitVec 64)}
    (hwl : ∀ q, Wr q → q ∈ wl) (hF : ∀ q, F q → ¬ Wr q) {s : MachineState} {P : MachineState → Prop}
    (hl : ¬ lib s.pc) (h : Sym.step1Acc Rd Wr Host.exe s P) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg s P :=
  Lift.stepAt_of_acc (fun d₁ d₂ h ↦ by subst h; exact fun _ _ ↦ rfl) (fun d₁ d₂ e₁ e₂ hd h₁ h₂ hag ↦ by
      subst hd
      exact Std.ExtHashMap.ext_getElem? fun q ↦ by
        rw [← Std.ExtHashMap.get?_eq_getElem?, ← Std.ExtHashMap.get?_eq_getElem?]
        by_cases hq : Wr q
        · exact (hag q (.inr hq)).symm
        · rw [h₂ q hq, h₁ q hq]) hwl hF hl h

/-- **Not at a cut of the parking path**: at the address of a directive `k + j` of positive size, `j` no cut. -/
def NB (k : Nat) (s : MachineState) : Prop :=
  ∃ j, s.pc = Host.addrOf (k + j) ∧ 0 < Host.layout.size (k + j) ∧ j ∉ pCuts

/-- **A step of the parking path's frame runs**: within `RW`, from a directive that is no cut. -/
abbrev PStep (lib : Int64 → Prop) (Call : LibCalls G)
    (Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop) (k : Nat)
    (tb : BitVec 64) (F : BitVec 64 → Prop) (sp : BitVec 64) (Lg : G → Prop) (s : MachineState)
    (P : MachineState → Prop) : Prop :=
  Lift.StepAt lib Call Spawn tb F (RW sp) Lg s P ∧ NB k s

/-- **A run of the loop's frame is a run within `RW`**, for any library states `Lg`, each step from a directive that
is no cut of the parking path. -/
theorem wsegL (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) {k : Nat} {tb sp : BitVec 64}
    {Lg : G → Prop} {F : BitVec 64 → Prop} (hF : ∀ q, F q → ¬ InRange (wframe sp) 80 q) {Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (PAcc k sp) Q s) :
    Eventually (PStep lib Call Spawn k tb F sp Lg) Q s := by
  induction h with
  | done s hq => exact .done s hq
  | step s mid hs _ ih =>
    by_cases hl : lib s.pc
    · have h1 := hs.1
      unfold Sym.step1Acc Executable.step at h1
      rw [hlib _ hl] at h1
      exact ih s h1
    · exact .step s mid ⟨Lift.stepAt_of_acc (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
        (fun _ h ↦ DrainWalk.mem_bytesOf h) hF hl hs.1, hs.2⟩ ih

/-- **A worker's step within a rely, in the run**, the library's state in `Lg`: quiet on `F`, its state after it an
end of the step. -/
theorem stepAt_runL (hsys : lib (Kraken.label! "syscall"))
    (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc) {r : Run (arch lib Call Spawn)} {i : Nat}
    {R : DataMem → DataMem → Prop} {Lg : G → Prop} {F : BitVec 64 → Prop} {m : Nat} {t : Thr MachineState}
    {s : MachineState} {mid : MachineState → Prop} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hat : Lift.At R t ((r.s m).view (arch lib Call Spawn) i) s) (hs : Lift.StepAt lib Call Spawn t.tb F R Lg s mid)
    (hIS : Lift.IS r i m) (hg : Lg (r.s (m + 1)).lib) (hg0 : Lg (r.s m).lib) :
    Lift.QuietAt r i F m ∧ ∃ l m₁, (r.s (m + 1)).thr i = some { t with st := l } ∧
      mid ⟨m₁, l.pc⟩ ∧ Lift.At R { t with st := l } ((r.s (m + 1)).view (arch lib Call Spawn) i) ⟨m₁, l.pc⟩ ∧
      l.data.regs = m₁.regs := by
  obtain ⟨l, hl, -, ⟨m₁, hm₁, hR₁, heq₁⟩, hk, hbuf⟩ :=
    (Lift.can_step_buf hsys hsp ht rfl hr hat hg0 hs).2 _ hIS.2 hg
  have hrg := congrArg MachineData.regs heq₁
  exact ⟨⟨hk, hbuf⟩, l, m₁, hl, hm₁, Lift.at_end hR₁ heq₁, hrg⟩


/-! ## Places after a step -/

section
variable {k : Nat} {f : PF}

/-- **After an access** at place `j` (its bytes apart from the frame, not `F`), the worker is at `j + 1` with what it
keeps; a step within equality on the view. -/
theorem cut_acc {tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop} {j : Nat} {st : MachineState}
    {a : BitVec 64} {n : Nat} {S' : Sym.SState} (hl : ¬ lib (Host.addrOf (k + j))) (hu : PAt k f j st)
    (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
    (hstep : Sym.step1Acc (InRange a n) (InRange a n) Host.exe st
      (fun st' ↦ Sym.Match (envA st.data a n) S' st'.data ∧ st'.pc = Host.addrOf (k + j + 1)))
    (hk : accOk S' n = true) (hmap : Mapped st.data.dmem a n) (hnw : a.toNat + n ≤ 2 ^ 64)
    (hfa : (wframe f.sp).toNat + 80 ≤ a.toNat ∨ a.toNat + n ≤ (wframe f.sp).toNat) (hF : ∀ q, F q → ¬ InRange a n q) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f (j + 1) st' ∧ Sym.Match (envA st.data a n) S' st'.data) :=
  stepAt_eq (wl := DrainWalk.bytesOf a n) (fun _ hq ↦ DrainWalk.mem_bytesOf hq) hF (by rw [hu.pc]; exact hl)
    (Kraken.Effects.AllAcc.post (fun st' ⟨hs, hpc⟩ ↦
      ⟨acc_pat (m := st.data) (pc := st.pc) hu.pk hu.rsp hs hk hmap hnw hfa hnf hpc, hs⟩) hstep)

/-- **A call's place on a view** that holds the frame as the call's state does. -/
theorem pcall_view {pc : Int64} {j : Nat} {s : MachineState} {d : DataMem} (hc : PCall k f.sp pc j s) (hpk : PK f s)
    (hfr : ∀ q, InRange (wframe f.sp) 80 q → d.get? q = s.data.dmem.get? q) :
    PCall k f.sp pc j (view s d) ∧ PK f (view s d) := by
  have hb : ∀ j < 80, d.get? (wframe f.sp + BitVec.ofNat 64 j) = s.data.dmem.get? (wframe f.sp + BitVec.ofNat 64 j) :=
    fun j hj ↦ hfr _ (DrainWalk.in_lt hj (by decide))
  refine ⟨⟨hc.1, ?_, hc.2.2.1, fun j hj ↦ by rw [show (view s d).data.dmem = d from rfl, hb j hj]; exact hc.2.2.2 j hj⟩,
    pk_of_same hpk rfl rfl rfl rfl hb⟩
  refine (ProverX64V3Clmul.Runtime.retOf_congr (m := s.data) (m' := (view s d).data) rfl fun j hj ↦ ?_).trans hc.2.1
  show d.get? _ = _
  rw [hc.2.2.1]
  exact hfr _ (DrainWalk.in_lt (a := wframe f.sp) (by omega : j < 80) (by decide))

/-- **Back from a call** to the place `j`: RSP 8 above the call's, the callee-saved registers kept, the direction
flag clear, memory as it was outside `X`, which holds no frame byte. -/
theorem ret_pat {pc : Int64} {j : Nat} {s l : MachineState} {X : BitVec 64 → Prop} (hc : PCall k f.sp pc j s)
    (hpk : PK f s) (hpc : l.pc = retOf s.data) (hrsp : rspOf l.data = rspOf s.data + 8#64)
    (hcs : ∀ g, calleeSaved g = true → reg l.data g = reg s.data g) (hdf : l.data.df = false)
    (hso : SameOutside s.data.dmem l.data.dmem X) (hX : ∀ q, X q → ¬ InRange (wframe f.sp) 80 q) : PAt k f j l :=
  ⟨hpc.trans hc.2.1, by rw [hrsp, hc.2.2.1, BitVec.sub_add_cancel],
    pk_of_same hpk (hcs .r14 rfl) (hcs .rbx rfl) (hcs .rbp rfl) (hdf.trans hpk.df.symm)
      fun j hj ↦ hso _ fun hx ↦ hX _ hx (DrainWalk.in_lt hj (by decide))⟩

end


/-- **A step within `R` to `P` is one to any weaker `Q`.** -/
theorem stepAt_post {tb : BitVec 64} {F : BitVec 64 → Prop} {R : DataMem → DataMem → Prop} {Lg : G → Prop}
    {s : MachineState} {P Q : MachineState → Prop} (hPQ : ∀ st, P st → Q st) (h : Lift.StepAt lib Call Spawn tb F R Lg s P) :
    Lift.StepAt lib Call Spawn tb F R Lg s Q := by
  have hE : ∀ st, Lift.EndIn R P st → Lift.EndIn R Q st := fun st ⟨m₁, hP, hR, he⟩ ↦ ⟨m₁, hPQ _ hP, hR, he⟩
  rcases h with ⟨hl, h⟩ | ⟨hl, hs, h⟩
  · exact .inl ⟨hl, fun d hd ↦ stepS.mono (fun st _ _ ⟨⟨h1, h2, h3⟩, h4⟩ ↦ ⟨⟨hE st h1, h2, h3⟩, h4⟩) (h d hd)⟩
  · refine .inr ⟨hl, hs, fun g d hg hd ↦ ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h g d hg hd
    exact ⟨h1, h2, h3, h4, h5, h6, fun Q' hQ' ↦ h7 Q' fun g' st ho he hk ↦ hQ' g' st ho (hE st he) hk⟩

/-! ## The pool's loads on the parking path, as steps within equality -/

/-- **A load of a pool word at place `j`** (`tWord o`, into `g`): a step within equality on the view to `j + 1`, the
word in `g`, the other registers and memory as they were, what the path keeps kept. -/
theorem load_cut {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hnw : NoWrap f.p poolBytes)
    {tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop} {j o : Nat} (ho : o + 8 ≤ poolBytes)
    (hz : BitVec.ofNat 64 o + BitVec.ofInt 64 (-(o : Int)) = 0#64) {g : Reg64} {S' S'' : Sym.SState}
    (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tWord o) S' = true)
    (hjR : DrainWalk.oneStep Closure0Closure1Closure12.code j (tWordRo o) S'' = true)
    (hg : S'.reg g = some (.load 0 0 8)) (hmem : S'.mem = []) (hrest : ∀ r, r ≠ g → S'.reg r = (tWord o).reg r)
    (hgs : g ≠ .rsp ∧ g ≠ .r14 ∧ g ≠ .rbx ∧ g ≠ .rbp)
    {st : MachineState} (hu : PAt k f j st) (hmap : Mapped st.data.dmem (f.p + BitVec.ofNat 64 o) 8) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st (fun st' ↦ PAt k f (j + 1) st' ∧
      reg st'.data g = BitVec.ofNat 64 (wordOf st.data.dmem (f.p + BitVec.ofNat 64 o) 8) ∧
      (∀ r, r ≠ g → reg st'.data r = reg st.data r) ∧ st'.data.dmem = st.data.dmem) := by
  have hst : st = ⟨st.data, Host.addrOf (k + j)⟩ := by rw [← hu.pc]
  have hb : reg st.data .r14 = f.p := hu.pk.r14
  have h1 := word_load hp ho hz hj hg hmem hrest hb hnw hmap
  have h2 := word_nowr hp ho hz hjR hb hnw hmap
  have h3 := Kraken.Effects.AllAcc.mono (fun _ h ↦ h) (fun _ h ↦ h.2) (DrainWalk.allAcc_and h1 h2)
  rw [← hst] at h3
  refine stepAt_eq (Wr := fun _ ↦ False) (wl := []) (fun _ h ↦ h.elim) (fun _ _ h ↦ h)
    (fun hl ↦ nolib_of_oneStep hp hlib hj (hu.pc ▸ hl)) (Kraken.Effects.AllAcc.post ?_ h3)
  rintro st' ⟨⟨hpc, hm, hdf, hgv, hr⟩, -⟩
  exact ⟨⟨hpc, (hr .rsp (Ne.symm hgs.1)).trans hu.rsp, pk_of_same hu.pk (hr .r14 (Ne.symm hgs.2.1))
    (hr .rbx (Ne.symm hgs.2.2.1)) (hr .rbp (Ne.symm hgs.2.2.2)) hdf fun j _ ↦ by rw [hm]⟩, hgv, hr, hm⟩

/-! ## The accesses of other bytes at the cuts, as steps within equality -/

section Acc
variable {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
  (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
  {tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop}
include hp hlib hnf

/-- The conditions of an access of the `n` bytes at `a` on the parking path: mapped, not wrapping, apart from the
frame, no byte of `F`. -/
def AccOk (f : PF) (F : BitVec 64 → Prop) (d : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped d a n ∧ a.toNat + n ≤ 2 ^ 64 ∧
    ((wframe f.sp).toNat + 80 ≤ a.toNat ∨ a.toNat + n ≤ (wframe f.sp).toNat) ∧ ∀ q, F q → ¬ InRange a n q

/-- **An access through `r + o`** (`tAt r n o`) at place `j` of the parking path: a step within equality to `j + 1`
and the walk's state. -/
theorem accAt_cut {j : Nat} {r : Reg64} {n : Nat} {o : Int} {S' : Sym.SState}
    (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tAt r n o) S' = true) (hk : accOk S' n = true)
    {st : MachineState} (hu : PAt k f j st) {a : BitVec 64} (ha : reg st.data r = a + BitVec.ofInt 64 (-o))
    (hA : AccOk f F st.data.dmem a n) (hn : n < 2 ^ 64) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f (j + 1) st' ∧ Sym.Match (envA st.data a n) S' st'.data) := by
  have hst : st = ⟨st.data, Host.addrOf (k + j)⟩ := by rw [← hu.pc]
  have h := acc_at (k := k) hp hj ha hA.1 hA.2.1 hn
  rw [← hst] at h
  exact cut_acc (nolib_of_oneStep hp hlib hj) hu hnf h hk hA.1 hA.2.1 hA.2.2.1 hA.2.2.2

/-- **The parked flag's `xchgb`** at place `j` (`tFlag b i`): a step within equality to `j + 1`. -/
theorem accFlag_cut {j : Nat} {b i : Reg64} {S' : Sym.SState}
    (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tFlag b i) S' = true)
    (hsym : Sym.mkAdd64 (Sym.mkAdd64 (.reg b) (Sym.mkBin .mul .W64 (.reg i) (.lit 8))) (.lit 16) =
      .bin .add .W64 (.bin .add .W64 (.reg b) (.bin .mul .W64 (.reg i) (.lit 8))) (.lit 16))
    (hk : accOk S' 1 = true) {st : MachineState} (hu : PAt k f j st) {a : BitVec 64}
    (ha : reg st.data b + reg st.data i * 8#64 + 16#64 = a) (hA : AccOk f F st.data.dmem a 1) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f (j + 1) st' ∧ Sym.Match (envA st.data a 1) S' st'.data) := by
  have hst : st = ⟨st.data, Host.addrOf (k + j)⟩ := by rw [← hu.pc]
  have h := acc_flag (k := k) hp hj hsym ha hA.1 hA.2.1
  rw [← hst] at h
  exact cut_acc (nolib_of_oneStep hp hlib hj) hu hnf h hk hA.1 hA.2.1 hA.2.2.1 hA.2.2.2

end Acc

/-! ## The errno call -/

/-- The worker's stack at a parking: the runtime's stack budget below its loop frame, and the frame. -/
def StackR (f : PF) (rt : Runtime) (q : BitVec 64) : Prop :=
  InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) (rt.budget + 80) q

/-- **The rely of a call from the parking path**: the other threads keep the worker's stack. -/
def RE (f : PF) (rt : Runtime) (d₁ d₂ : DataMem) : Prop := ∀ q, StackR f rt q → d₂.get? q = d₁.get? q

section
variable {k : Nat} {f : PF}

omit [Host] in
theorem stackR_of {rt : Runtime} (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
    {q : BitVec 64} (h : InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget q ∨ InRange (wframe f.sp) 80 q) :
    StackR f rt q := by
  unfold StackR InRange at *
  rcases h with h | h <;> bv_omega

/-- **The call of `__errno_location`** (176, back at 177) from the parking path, by `ErrnoCalls`, within `RE`: it writes
only the stack below the frame, and returns to 177 with RAX the thread's `errno` word, the callee-saved registers
kept. -/
theorem errno_stepAt {rt : Runtime} {off tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop}
    (hE : ErrnoCalls rt Call off) (hl : lib (Kraken.label! "__errno_location"))
    (hne : Kraken.label! "__errno_location" ≠ Kraken.label! "syscall") {s : MachineState}
    (hc : PCall k f.sp (Kraken.label! "__errno_location") 177 s) (hpk : PK f s)
    (hsp : ∀ g d g' st' o, Lg g → RE f rt s.data.dmem d → ¬ Spawn tb g (view s d) g' st' o)
    (hLg : ∀ g, Lg g → Call.ok g ∧ ∀ q, StackR f rt q → ¬ Call.own g q)
    (hstk : Mapped s.data.dmem (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget) (hal : f.sp.toNat % 16 = 0)
    (hnb : rt.budget ≤ (wframe f.sp).toNat) (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
    (hF : ∀ q, F q → ¬ InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget q) :
    Lift.StepAt lib Call Spawn tb F (RE f rt) Lg s (fun st' ↦ PAt k f 177 st' ∧ reg st'.data .rax = tb + off ∧
      ∀ g, calleeSaved g = true → reg st'.data g = reg s.data g) := by
  have hrsp : rspOf s.data = wframe f.sp := hc.2.2.1
  refine Start.stepAt_errno (Wr := InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget)
    (wl := DrainWalk.bytesOf (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget) hE (by rw [hc.1]; exact hl)
    (by rw [hc.1]; exact hne) hc.1
    hsp (fun g d hg hd ↦ ?_) (fun q hq ↦ by rw [← hrsp]; exact hq) (fun _ hq ↦ DrainWalk.mem_bytesOf hq) hF
    (fun g hg q hq ↦ (hLg g hg).2 q (stackR_of hnf (.inl hq))) (fun g d g' st' hg hd hret ↦ ?_)
    (fun _ _ _ ↦ rfl) (fun g' d₁ d₂ d₃ hg h12 h3 q hq ↦ (h3 q ((hLg g' hg).2 q hq)).trans (h12 q hq))
  · -- the call's premises on the view
    refine ⟨(hLg g hg).1, ⟨?_, ?_, fun i hi ↦ ?_⟩, hpk.df, ?_, fun q hq ↦ ?_, trivial⟩
    · show rt.budget ≤ (rspOf s.data).toNat; rw [hrsp]; exact hnb
    · show (rspOf s.data).toNat + 8 ≤ 2 ^ 64; rw [hrsp]; omega
    · show (d.get? (rspOf s.data - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i)).isSome
      rw [hrsp]
      have hin : StackR f rt (wframe f.sp - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i) := by
        unfold StackR InRange; bv_omega
      rw [hd _ hin]
      by_cases hib : i < rt.budget
      · exact hstk i hib
      · have e : wframe f.sp - BitVec.ofNat 64 rt.budget + BitVec.ofNat 64 i =
            wframe f.sp + BitVec.ofNat 64 (i - rt.budget) := by bv_omega
        rw [e]; exact hpk.mapped _ (by omega)
    · show (rspOf s.data).toNat % 16 = 8; rw [hrsp]; simp only [wframe]; bv_omega
    · rcases hq with hq | hq | hq
      · refine (hLg g hg).2 q ?_
        have : InRange (rspOf s.data - BitVec.ofNat 64 rt.budget) (rt.budget + 8) q := hq
        rw [hrsp] at this
        unfold StackR InRange at *; bv_omega
      · exact hq.elim
      · exact hq.elim
  · -- the return
    obtain ⟨hpc, hr8, hso, hsv, -, hdf, rfl, hax⟩ := hret
    obtain ⟨hc', hpk'⟩ := pcall_view hc hpk (fun q hq ↦ hd q (stackR_of hnf (.inr hq)))
    refine ⟨ret_pat hc' hpk' hpc hr8 (fun g hg ↦ hsv.1 g hg) hdf hso fun q hq hf ↦ ?_, hax,
      fun g hg ↦ hsv.1 g hg⟩
    rcases hq with (hq | hq) | hq | hq
    · have : InRange (rspOf s.data - BitVec.ofNat 64 rt.budget) rt.budget q := hq
      rw [hrsp] at this
      unfold InRange at *; bv_omega
    · exact hq
    · exact (hLg _ hg).2 q (stackR_of hnf (.inr hf)) hq
    · exact (hLg _ hg).2 q (stackR_of hnf (.inr hf)) hq

end


/-! ## The futex wait -/

/-- **Another thread's step leaves thread `i` as it is**, in any mode, but that a wake may wake it; and its buffer. -/
theorem others_keep_any {S S' : Sys MachineState DataMem Ent G} {i j : Nat} {t : Thr MachineState}
    (hs : Step (arch lib Call Spawn) j S S') (hji : j ≠ i) (ht : S.thr i = some t) :
    (S'.thr i = some t ∨ ((∃ a, t.mode = .asleep a) ∧ S'.thr i = some { t with mode := .woken })) ∧
      S'.buf i = S.buf i := by
  have hij : i ≠ j := fun h => hji h.symm
  cases hs with
  | exec => simp [Sys.set, hij, ht]
  | execD => simp [Sys.set, hij, ht]
  | sleep => simp [Sys.set, hij, ht]
  | spurious => simp [Sys.set, hij, ht]
  | resume => simp [Sys.set, hij, ht]
  | wake W _ _ _ _ _ _ hW _ =>
    by_cases hw : W i
    · obtain ⟨t', ht', hm⟩ := hW i hw
      rw [ht] at ht'; cases ht'
      exact ⟨.inr ⟨⟨_, hm⟩, by simp [hij, hw, ht]⟩, rfl⟩
    · simp [hij, hw, ht]
  | spawn jj _ _ _ hj _ =>
    have hi : i ≠ jj := by intro e; subst e; rw [ht] at hj; cases hj
    simp [hij, hi, ht]

/-- The return of the pinned futex wait from `m`, the library's state `g` (`FutexWaitIn`'s). -/
def FutRet (rt : Runtime) (off tb : BitVec 64) (g : G) (m : MachineData) (l : MachineState) : Prop :=
  Start.LibRet rt Call (fun _ ↦ InRange (tb + off) 4) (fun _ _ ↦ False)
    (fun g' m m' ↦ g' = g ∧ ((reg m' .rax = 0#64 ∧ ErrnoKept (tb + off) m m') ∨ FutexFailed (tb + off) m')) g g m l

variable (lib Call Spawn) in
/-- **A move of the pinned futex wait** returns by `FutexWaitIn`, the library's state kept, its entries turning
memory into the return's. -/
theorem futex_moves {rt : Runtime} {off : BitVec 64} (hsys : lib (Kraken.label! "syscall"))
    (hFC : FutexCalls rt Call off) {tb : BitVec 64} {g g' : G} {st : MachineState} {d : DataMem}
    {l : MachineState} {es : List Ent} (hpc : st.pc = Kraken.label! "syscall") (hpre : FutexWaitPre (view st d).data)
    (h : Moves (arch lib Call Spawn) tb g (st, d) g' (l, es)) :
    g' = g ∧ FutRet (Call := Call) rt off tb g (view st d).data l ∧ es.foldl Ent.apply d = l.data.dmem := by
  obtain ⟨h1, h2⟩ := h
  have hc0 : Call.call tb g (view st d) _ := h1.elim (fun h ↦ h.2) fun h ↦ absurd (hpc ▸ hsys) h.1
  obtain ⟨-, -, hiff, -⟩ := (hFC tb g (view st d) hpc).2 hpre
  have hw := (hiff _).1 hc0
  exact h2 (fun g'' (le : MachineState × List Ent) ↦ g'' = g ∧
      FutRet (Call := Call) rt off tb g (view st d).data le.1 ∧ le.2.foldl Ent.apply d = le.1.data.dmem)
    (.inl ⟨hpc ▸ hsys, (hiff _).2 ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
      hw.2.2.2.2.2.2.1, fun g'' st' hr es' hes ↦ by
        obtain rfl := hr.2.2.2.2.2.2.1
        exact ⟨rfl, hr, hes.1⟩⟩⟩)

/-- **A step of thread `i` at the pinned futex wait** (`syscall` with RDI `202`, RDX `137`, R8 `0`; no
`pthread_create` there): it sleeps (running, its buffer empty), wakes for no reason (asleep), or returns by
`FutexWaitIn` (running or woken, its buffer empty), the library's state kept, memory the return's. -/
theorem futex_step {rt : Runtime} {off : BitVec 64} (hsys : lib (Kraken.label! "syscall"))
    (hFC : FutexCalls rt Call off)
    (hns : ∀ tb g st g' st' o, Spawn tb g st g' st' o → st.pc ≠ Kraken.label! "syscall")
    {S S' : Sys MachineState DataMem Ent G} {i : Nat} {t : Thr MachineState} (ht : S.thr i = some t)
    (hpc : t.st.pc = Kraken.label! "syscall") (hdi : reg t.st.data .rdi = 202#64) (hdx : reg t.st.data .rdx = 137#64)
    (h8 : reg t.st.data .r8 = 0#64) (hpre : S.buf i = [] → FutexWaitPre (view t.st S.mem).data)
    (hs : Step (arch lib Call Spawn) i S S') :
    (∃ a, t.mode = .run ∧ S.buf i = [] ∧ S' = S.set i { t with mode := .asleep a } S.mem [] S.lib) ∨
    (∃ a, t.mode = .asleep a ∧ S' = S.set i { t with mode := .woken } S.mem (S.buf i) S.lib) ∨
    ((t.mode = .run ∨ t.mode = .woken) ∧ S.buf i = [] ∧ ∃ l,
      S' = S.set i { t with st := l, mode := .run } l.data.dmem [] S.lib ∧
      FutRet (Call := Call) rt off t.tb S.lib (view t.st S.mem).data l) := by
  have hwait : (arch lib Call Spawn).wait t.st ≠ none := by
    simp [arch, hpc, hdi, hdx, h8]
  have hwake : (arch lib Call Spawn).wake t.st = none := by
    simp [arch, hpc, hdi, hdx]
  cases hs with
  | exec ht' _ _ hw =>
    rw [ht] at ht'; cases ht'; exact absurd hw hwait
  | execD ht' hr _ _ hb _ hm hv =>
    rw [ht] at ht'; cases ht'
    obtain ⟨rfl, hret, hes⟩ := futex_moves lib Call Spawn hsys hFC hpc (hpre hb) hm
    refine .inr (.inr ⟨.inl hr, hb, _, ?_, hret⟩)
    rw [← hv, ← hes, ← hr]; rfl
  | sleep ht' hr hb _ _ =>
    rw [ht] at ht'; cases ht'
    exact .inl ⟨_, hr, hb, rfl⟩
  | wake W ht' _ _ hw =>
    rw [ht] at ht'; cases ht'; rw [hwake] at hw; cases hw
  | spurious ht' hm =>
    rw [ht] at ht'; cases ht'
    exact .inr (.inl ⟨_, hm, rfl⟩)
  | resume ht' hm hb hmv hv =>
    rw [ht] at ht'; cases ht'
    obtain ⟨rfl, hret, hes⟩ := futex_moves lib Call Spawn hsys hFC hpc (hpre hb) hmv
    refine .inr (.inr ⟨.inr hm, hb, _, ?_, hret⟩)
    rw [← hv, ← hes]; rfl
  | spawn _ ht' _ _ _ hsp =>
    rw [ht] at ht'; cases ht'
    exact absurd (by rw [← hpc]; rfl) (hns _ _ _ _ _ _ hsp.1)


/-- **Back from the futex wait** (174): the return of `FutexWaitIn` from the call's place, the frame none of the
library's and apart from the `errno` word: the place 174, the callee-saved registers kept. -/
theorem fut_ret_pat {k : Nat} {f : PF} {rt : Runtime} {off tb : BitVec 64} {g : G} {s l : MachineState}
    (hc : PCall k f.sp (Kraken.label! "syscall") 174 s) (hpk : PK f s)
    (hret : FutRet (Call := Call) rt off tb g s.data l) (hown : ∀ q, InRange (wframe f.sp) 80 q → ¬ Call.own g q)
    (herr : ∀ q, InRange (tb + off) 4 q → ¬ InRange (wframe f.sp) 80 q) (hnb : rt.budget ≤ (wframe f.sp).toNat)
    (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) :
    PAt k f 174 l ∧ ∀ r, calleeSaved r = true → reg l.data r = reg s.data r := by
  obtain ⟨hpc, hr8, hso, hsv, -, hdf, -⟩ := hret
  refine ⟨ret_pat hc hpk hpc hr8 (fun r hr ↦ hsv.1 r hr) hdf hso fun q hq hf ↦ ?_, fun r hr ↦ hsv.1 r hr⟩
  rcases hq with (hq | hq) | hq | hq
  · have h1 : InRange (rspOf s.data - BitVec.ofNat 64 rt.budget) rt.budget q := hq
    have h2 : rspOf s.data = f.sp - 8#64 := hc.2.2.1
    rw [h2] at h1
    simp only [wframe] at hnb hnf hf
    unfold InRange at h1 hf; bv_omega
  · exact herr q hq hf
  · exact hown q hf hq
  · exact hown q hf hq

/-! ## Where a worker stands on its parking path -/

section Pos
variable {k : Nat} {f : PF}

/-- **The bytes the parking path writes beyond its loop frame**: the parked flag, the `Thread`'s strong count, its
parker's state, the thread's `errno` word and the stack budget below the frame (the calls' scratch). -/
def ParkWr (f : PF) (rt : Runtime) (cur wp tb off q : BitVec 64) : Prop :=
  InRange (wp + f.q56 * 8#64 + 16#64) 1 q ∨ InRange cur 8 q ∨ InRange (cur + 40#64) 4 q ∨ InRange (tb + off) 4 q ∨
    InRange (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget q

variable (Call) in
/-- **The library's states the path's calls start from**: in order, owning none of the worker's stack and `errno`. -/
def ParkLg (f : PF) (rt : Runtime) (tb off : BitVec 64) (g : G) : Prop :=
  Call.ok g ∧ ∀ q, StackR f rt q ∨ InRange (tb + off) 4 q → ¬ Call.own g q

/-- **The registers at each cut of the parking path** (`cur` the `Thread`, `wp` the workers' array). -/
def CutRegs (f : PF) (cur wp tb off : BitVec 64) : Nat → MachineState → Prop
  | 75, st => reg st.data .r13 = f.w64 ∧ reg st.data .rax = wp ∧ reg st.data .rdx = f.q56
  | 80, st => reg st.data .r13 = f.w64 ∧ reg st.data .rax = f.cura
  | 83, st => reg st.data .r13 = f.w64 ∧ reg st.data .r12 = cur + 16#64
  | 86, st => reg st.data .r13 = f.w64 ∧ reg st.data .r12 = cur
  | 89, st => reg st.data .r12 = cur
  | 102, st => reg st.data .r13 = f.w64 ∧ reg st.data .rcx = wp ∧ reg st.data .rsi = f.q56
  | 154, st => reg st.data .r12 = cur ∧ reg st.data .r13 = cur + 40#64
  | 160, st => reg st.data .r12 = cur ∧ reg st.data .r13 = cur + 40#64 ∧ Z24 f st.data.dmem
  | 177, st => reg st.data .r12 = cur ∧ reg st.data .r13 = cur + 40#64 ∧ Z24 f st.data.dmem ∧
      reg st.data .rax = tb + off
  | j, st => j ∈ [69, 72, 76, 95, 98, 103] ∧ reg st.data .r13 = f.w64

/-- **Where a run of the parking path stops**, at the state `st`, the parking at `n₀`, by `m`: a cut with its
registers, the calls of `__errno_location` and of the futex with their data, a stop entry, the `ud2`, or back at 66
(R13 the remembered generation) or at 195 (R12 a generation read on the view since `n₀`, other than R13). -/
inductive PT (r : Run (arch lib Call Spawn)) (i k : Nat) (f : PF) (cur wp tb off : BitVec 64) (n₀ m : Nat)
    (st : MachineState) : Prop
  | cut (j : Nat) : PAt k f j st → CutRegs f cur wp tb off j st → PT r i k f cur wp tb off n₀ m st
  | ecall : PCall k f.sp (Kraken.label! "__errno_location") 177 st → PK f st → reg st.data .r12 = cur →
      reg st.data .r13 = cur + 40#64 → Z24 f st.data.dmem → PT r i k f cur wp tb off n₀ m st
  | fut : PCall k f.sp (Kraken.label! "syscall") 174 st → PK f st → reg st.data .r12 = cur →
      reg st.data .r13 = cur + 40#64 → WaitArgs st.data → Z24 f st.data.dmem → PT r i k f cur wp tb off n₀ m st
  | stop : AtStop st → PT r i k f cur wp tb off n₀ m st
  | ud2 : st.pc = Host.addrOf (k + 283) → PT r i k f cur wp tb off n₀ m st
  | back66 : PAt k f 66 st → reg st.data .r13 = f.w64 → PT r i k f cur wp tb off n₀ m st
  | back195 : PAt k f 195 st → reg st.data .r13 = f.w64 → reg st.data .r12 ≠ reg st.data .r13 →
      (∃ l, n₀ ≤ l ∧ l ≤ m ∧ reg st.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) f.p 8)) →
      PT r i k f cur wp tb off n₀ m st

theorem PT.mono {r : Run (arch lib Call Spawn)} {i : Nat} {cur wp tb off : BitVec 64} {n₀ m m' : Nat}
    (hm : m ≤ m') {st : MachineState} : PT r i k f cur wp tb off n₀ m st → PT r i k f cur wp tb off n₀ m' st
  | .cut j h1 h2 => .cut j h1 h2
  | .ecall h1 h2 h3 h4 h5 => .ecall h1 h2 h3 h4 h5
  | .fut h1 h2 h3 h4 h5 h6 => .fut h1 h2 h3 h4 h5 h6
  | .stop h => .stop h
  | .ud2 h => .ud2 h
  | .back66 h1 h2 => .back66 h1 h2
  | .back195 h1 h2 h3 ⟨l, h4, h5, h6⟩ => .back195 h1 h2 h3 ⟨l, h4, by omega, h6⟩

end Pos

/-! ## From each step's end to the next stop of the parking path -/

section Chain
variable {k : Nat} {f : PF} {r : Run (arch lib Call Spawn)} {i : Nat} {cur wp tb off : BitVec 64} {n₀ m : Nat}
  (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

omit hp hnw in
theorem panic_stop {st : MachineState} {j : Nat} (h : PCall k f.sp panicL j st) : AtStop st :=
  ⟨"_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check", by simp [stopEntries], h.1⟩

/-- After the length's load (70). -/
theorem chain70 {u : MachineState} (hu : PAt k f 70 u) (h13 : reg u.data .r13 = f.w64) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 72 h1 ⟨by decide, h2.trans h13⟩)
    fun h ↦ .stop (panic_stop h)) (prun70 hp hnw hu)

/-- After the array's load (73). -/
theorem chain73 {u : MachineState} (hu : PAt k f 73 u) (h13 : reg u.data .r13 = f.w64)
    (hax : reg u.data .rax = wp) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ ↦ .cut 75 h1 ⟨h2.trans h13, h3.trans hax, h4⟩)
    (prun73 hp hnw hu)

/-- After the generation's load (77). -/
theorem chain77 {u : MachineState} (hu : PAt k f 77 u) (h13 : reg u.data .r13 = f.w64) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 95 h1 ⟨by decide, h2.trans h13⟩)
    fun ⟨h1, h2, h3⟩ ↦ .cut 80 h1 ⟨h2.trans h13, h3⟩) (prun77 hp hnw hu)

/-- After `CURRENT`'s load (81), `CURRENT` the `Thread` plus 16, above 2. -/
theorem chain81 {u : MachineState} (hu : PAt k f 81 u) (h13 : reg u.data .r13 = f.w64)
    (h12 : reg u.data .r12 = cur + 16#64) (h2 : 2 < (cur + 16#64).toNat) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ .cut 83 h1 ⟨h3.trans h13, h2.trans h12⟩)
    (prun81 hp hnw hu (by rw [h12]; exact h2))

/-- After the count's `lock incq` (84). -/
theorem chain84 {u : MachineState} (hu : PAt k f 84 u) (h13 : reg u.data .r13 = f.w64)
    (h12 : reg u.data .r12 = cur + 16#64) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun h ↦ .ud2 h.pc)
    fun ⟨h1, h2, h3⟩ ↦ .cut 86 h1 ⟨h3.trans h13, h2⟩) (prun84 hp hnw hu h12)

/-- After the parker's `lock decl` (87). -/
theorem chain87 {u : MachineState} (hu : PAt k f 87 u) (h12 : reg u.data .r12 = cur) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ .cut 160 h1 ⟨h2.trans h12, by rw [h3, h12], h4⟩)
    fun ⟨h1, h2⟩ ↦ .cut 89 h1 (h2.trans h12)) (prun87 hp hnw hu)

/-- After the count's `lock decq` (90), ZF clear (the count was not 1). -/
theorem chain90 {u : MachineState} (hu : PAt k f 90 u) (hz : u.data.status.zf = false) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 95 h1 ⟨by decide, h2⟩)
    fun h ↦ absurd (h.symm.trans hz) (by decide)) (prun90 hp hnw hu)

/-- After the length's load (96). -/
theorem chain96 {u : MachineState} (hu : PAt k f 96 u) (h13 : reg u.data .r13 = f.w64) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 98 h1 ⟨by decide, h2.trans h13⟩)
    fun h ↦ .stop (panic_stop h)) (prun96 hp hnw hu)

/-- After the array's load (99). -/
theorem chain99 {u : MachineState} (hu : PAt k f 99 u) (h13 : reg u.data .r13 = f.w64)
    (hcx : reg u.data .rcx = wp) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ ↦ .cut 102 h1 ⟨h2.trans h13, h3.trans hcx, h4⟩)
    (prun99 hp hnw hu)

/-- After the generation's load on the way back (104), R12 the generation read at `l`. -/
theorem chain104 {u : MachineState} (hu : PAt k f 104 u) (h13 : reg u.data .r13 = f.w64) {l : Nat}
    (hl : n₀ ≤ l ∧ l ≤ m)
    (h12 : reg u.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) f.p 8)) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ h3.elim (fun ⟨h4, _⟩ ↦ .back66 h4 (h2.trans h13))
    fun ⟨h4, h5⟩ ↦ .back195 h4 (h2.trans h13) (by rw [h1, h2]; exact h5) ⟨l, hl.1, hl.2, h1.trans h12⟩)
    (prun104 hp hnw hu)

/-- After the parker's `lock cmpxchgl` (155). -/
theorem chain155 {u : MachineState} (hu : PAt k f 155 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 89 h1 (h2.trans h12))
    fun ⟨h1, h2, h3, h4⟩ ↦ .cut 160 h1 ⟨h2.trans h12, h3.trans h13, h4⟩) (prun155 hp hnw hu)

/-- After the parker's load (161). -/
theorem chain161 {u : MachineState} (hu : PAt k f 161 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) (hz : Z24 f u.data.dmem) (ha : (cur + 40#64).toNat % 4 = 0) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ .cut 154 h1 ⟨h2.trans h12, h3.trans h13⟩)
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ .fut h1 h2 (h3.trans h12) (h4.trans h13) h5 h6)
    (prun161 hp hnw hu hz (by rw [h13]; exact ha))

/-- After the futex returns (174). -/
theorem chain174 {u : MachineState} (hu : PAt k f 174 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) (hz : Z24 f u.data.dmem) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ .cut 154 h1 ⟨h2.trans h12, h3.trans h13⟩)
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ .ecall h1 h2 (h3.trans h12) (h4.trans h13) h5) (prun174 hp hnw hu hz)

/-- After `errno`'s load (178). -/
theorem chain178 {u : MachineState} (hu : PAt k f 178 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) (hz : Z24 f u.data.dmem) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ .cut 160 h1 ⟨h2.trans h12, h3.trans h13, h4⟩)
    fun ⟨h1, h2, h3⟩ ↦ .cut 154 h1 ⟨h2.trans h12, h3.trans h13⟩) (prun178 hp hnw hu hz)

end Chain

/-! ## Each access cut's step, with the registers the next run needs -/

section Cuts
variable {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
  (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
  {tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop} {cur wp tb' off : BitVec 64}
include hp hlib hnf

/-- The parked flag set (75). -/
theorem step75 {st : MachineState} (hu : PAt k f 75 st) (hr : CutRegs f cur wp tb' off 75 st)
    (hA : AccOk f F st.data.dmem (wp + f.q56 * 8#64 + 16#64) 1) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 76 st' ∧ reg st'.data .r13 = f.w64) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r13 _ rfl).trans hr.1⟩)
    (accFlag_cut hp hlib hnf ok75 (by decide +kernel) (by decide +kernel) hu (by rw [hr.2.1, hr.2.2]) hA)

/-- The parked flag cleared (102). -/
theorem step102 {st : MachineState} (hu : PAt k f 102 st) (hr : CutRegs f cur wp tb' off 102 st)
    (hA : AccOk f F st.data.dmem (wp + f.q56 * 8#64 + 16#64) 1) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 103 st' ∧ reg st'.data .r13 = f.w64) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r13 _ rfl).trans hr.1⟩)
    (accFlag_cut hp hlib hnf ok102 (by decide +kernel) (by decide +kernel) hu (by rw [hr.2.1, hr.2.2]) hA)

/-- `CURRENT`'s load (80), `CURRENT` the `Thread` plus 16. -/
theorem step80 {st : MachineState} (hu : PAt k f 80 st) (hr : CutRegs f cur wp tb' off 80 st)
    (hA : AccOk f F st.data.dmem f.cura 8) (hw : WordAt st.data.dmem f.cura 8 (cur + 16#64).toNat) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 81 st' ∧ reg st'.data .r13 = f.w64 ∧ reg st'.data .r12 = cur + 16#64) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r13 _ rfl).trans hr.1, by
      refine (hs.regs .r12 _ rfl).trans ?_
      rw [show (Sym.load 0 0 8).eval (envA st.data f.cura 8) = _ from Start.load_frame hA.1 (Nat.le_refl _),
        BitVec.add_zero, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩)
    (accAt_cut hp hlib hnf ok80 (by decide +kernel) hu (by rw [hr.2]; simp) hA (by decide))

/-- The count's `lock incq` (83). -/
theorem step83 {st : MachineState} (hu : PAt k f 83 st) (hr : CutRegs f cur wp tb' off 83 st)
    (hA : AccOk f F st.data.dmem cur 8) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 84 st' ∧ reg st'.data .r13 = f.w64 ∧ reg st'.data .r12 = cur + 16#64) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r13 _ rfl).trans hr.1, (hs.regs .r12 _ rfl).trans rfl⟩)
    (accAt_cut hp hlib hnf ok83 (by decide +kernel) hu (by rw [hr.2]; rfl) hA (by decide))

/-- The parker's `lock decl` (86). -/
theorem step86 {st : MachineState} (hu : PAt k f 86 st) (hr : CutRegs f cur wp tb' off 86 st)
    (hA : AccOk f F st.data.dmem (cur + 40#64) 4) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 87 st' ∧ reg st'.data .r12 = cur) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r12 _ rfl).trans (by
      show cur + 40#64 + BitVec.ofInt 64 (-40) = cur
      rw [show BitVec.ofInt 64 (-40) = -40#64 by decide]; bv_omega)⟩)
    (accAt_cut hp hlib hnf ok86 (by decide +kernel) hu (by rw [hr.2]; show cur = cur + 40#64 + -40#64; bv_omega) hA
      (by decide))

/-- The count's `lock decq` (89), the count at least 2: ZF clear. -/
theorem step89 {st : MachineState} (hu : PAt k f 89 st) (hr : CutRegs f cur wp tb' off 89 st)
    (hA : AccOk f F st.data.dmem cur 8) {c : Nat} (hw : WordAt st.data.dmem cur 8 c) (hc : 2 ≤ c) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 90 st' ∧ st'.data.status.zf = false) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, by
      refine (hs.flags.2.1 _ rfl).trans ?_
      have hl : (Sym.load 0 0 8).eval (envA st.data cur 8) = BitVec.ofNat 64 c := by
        rw [Start.load_frame hA.1 (Nat.le_refl _), BitVec.add_zero, hw.2]
      have hl' : (envA st.data cur 8).load 0 0 8 = BitVec.ofNat 64 c := hl
      have hlt : c < 2 ^ 64 := hw.2 ▸ (wordOf_lt_pow st.data.dmem cur 8).trans_eq (by norm_num)
      simp only [SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low64, ext64]
      rw [hl']
      simp only [beq_eq_false_iff_ne, ne_eq]
      intro h
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      simp at this; omega⟩)
    (accAt_cut hp hlib hnf ok89 (by decide +kernel) hu (by rw [hr]; simp) hA (by decide))

/-- The parker's load (160). -/
theorem step160 {st : MachineState} (hu : PAt k f 160 st) (hr : CutRegs f cur wp tb' off 160 st)
    (hA : AccOk f F st.data.dmem (cur + 40#64) 4) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 161 st' ∧ reg st'.data .r12 = cur ∧ reg st'.data .r13 = cur + 40#64 ∧
        Z24 f st'.data.dmem) :=
  stepAt_post (fun st' ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r12 _ rfl).trans hr.1, (hs.regs .r13 _ rfl).trans
      (by show cur + 40#64 + BitVec.ofInt 64 0 = _; rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]),
      by have := hs.dmem_eq_ro (envA_wf hA.1 hA.2.1).toWFRo (by decide +kernel)
         show st'.data.dmem.get? _ = _; rw [this]; exact hr.2.2⟩)
    (accAt_cut hp hlib hnf ok160 (by decide +kernel) hu (by rw [hr.2.1]; simp) hA (by decide))

/-- `errno`'s load (177). -/
theorem step177 {st : MachineState} (hu : PAt k f 177 st) (hr : CutRegs f cur wp tb' off 177 st)
    (hA : AccOk f F st.data.dmem (tb' + off) 4) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 178 st' ∧ reg st'.data .r12 = cur ∧ reg st'.data .r13 = cur + 40#64 ∧
        Z24 f st'.data.dmem) :=
  stepAt_post (fun st' ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r12 _ rfl).trans hr.1, (hs.regs .r13 _ rfl).trans hr.2.1,
      by have := hs.dmem_eq_ro (envA_wf hA.1 hA.2.1).toWFRo (by decide +kernel)
         show st'.data.dmem.get? _ = _; rw [this]; exact hr.2.2.1⟩)
    (accAt_cut hp hlib hnf ok177 (by decide +kernel) hu (by rw [hr.2.2.2]; simp) hA (by decide))

/-- **The parker's `lock cmpxchgl`** (154): a step within equality on the view to 155, R12 the `Thread`, R13 its
parker's state. -/
theorem step154 {st : MachineState}
    (hu : PAt k f 154 st) (hr : CutRegs f cur wp tb' off 154 st) (hA : AccOk f F st.data.dmem (cur + 40#64) 4) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 155 st' ∧ reg st'.data .r12 = cur ∧ reg st'.data .r13 = cur + 40#64) := by
  have hst : st = ⟨st.data, Host.addrOf (k + 154)⟩ := by rw [← hu.pc]
  have h := cas154 (k := k) hp hr.2 hA.1 hA.2.1
  rw [← hst] at h
  have e0 : ∀ x : BitVec 64, x + BitVec.ofInt 64 0 = x := fun x ↦ by simp
  refine stepAt_eq (wl := DrainWalk.bytesOf (cur + 40#64) 4) (fun _ hq ↦ DrainWalk.mem_bytesOf hq) hA.2.2.2
    (fun hl ↦ by
      obtain ⟨dd, hd, hz⟩ : ∃ d, [d].IsInfixAt Host.prog (k + 154) ∧ 0 < Host.layout.size (k + 154) :=
        ⟨_, Sym.Cfg.placed_infix hp casPD_at, by
          unfold Kraken.Layout.size; rw [(Sym.Cfg.placed_infix hp casPD_at).cons.1]; exact Host.layout.instrSize_pos _⟩
      obtain ⟨pre, h1, -⟩ := Host.directivesAtAddress_addrOf hd.cons.1 hz
      have h2 := h1.symm.trans (hlib _ (hu.pc ▸ hl))
      simp at h2)
    (Kraken.Effects.AllAcc.post (fun st' ⟨hs, hpc⟩ ↦ ?_) h)
  rcases hs with hs | hs
  · exact ⟨acc_pat (m := st.data) (pc := st.pc) hu.pk hu.rsp hs casPR_ok.1 hA.1 hA.2.1 hA.2.2.1 hnf hpc,
      (hs.regs .r12 _ casPR_ok.2.2.1).trans hr.1, (hs.regs .r13 _ casPR_ok.2.2.2.2.1).trans (e0 _)⟩
  · exact ⟨acc_pat (m := st.data) (pc := st.pc) hu.pk hu.rsp hs casPR_ok.2.1 hA.1 hA.2.1 hA.2.2.1 hnf hpc,
      (hs.regs .r12 _ casPR_ok.2.2.2.1).trans hr.1, (hs.regs .r13 _ casPR_ok.2.2.2.2.2).trans (e0 _)⟩

end Cuts

/-! ## Each load cut's step -/

section LoadCuts
variable {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
  (hlib : ∀ pc, lib pc → Host.exe.directivesAtAddress pc = []) (hnw : NoWrap f.p poolBytes)
  {tb : BitVec 64} {Lg : G → Prop} {F : BitVec 64 → Prop}
include hp hlib hnw

/-- The length's load (69 or 95), into RSI: to the next place, R13 kept. -/
theorem stepLen {j : Nat} (hj : j = 69 ∨ j = 95) {st : MachineState} (hu : PAt k f j st)
    (hmap : Mapped st.data.dmem (f.p + BitVec.ofNat 64 584) 8) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f (j + 1) st' ∧ reg st'.data .r13 = reg st.data .r13) := by
  rcases hj with rfl | rfl
  · exact stepAt_post (fun _ ⟨h1, _, h3, _⟩ ↦ ⟨h1, h3 .r13 (by decide)⟩)
      (load_cut (g := .rsi) hp hlib hnw (by decide) (by decide) ok69 ok69R rfl rfl
        (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) (by decide) hu hmap)
  · exact stepAt_post (fun _ ⟨h1, _, h3, _⟩ ↦ ⟨h1, h3 .r13 (by decide)⟩)
      (load_cut (g := .rsi) hp hlib hnw (by decide) (by decide) ok95 ok95R rfl rfl
        (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) (by decide) hu hmap)

/-- The array's load at 72, into RAX. -/
theorem step72 {st : MachineState} (hu : PAt k f 72 st) {wp : BitVec 64}
    (hw : WordAt st.data.dmem (f.p + BitVec.ofNat 64 576) 8 wp.toNat) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 73 st' ∧ reg st'.data .r13 = reg st.data .r13 ∧ reg st'.data .rax = wp) :=
  stepAt_post (fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h3 .r13 (by decide), by
      rw [h2, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩)
    (load_cut (g := .rax) hp hlib hnw (by decide) (by decide) ok72 ok72R rfl rfl
      (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) (by decide) hu hw.1)

/-- The array's load at 98, into RCX. -/
theorem step98 {st : MachineState} (hu : PAt k f 98 st) {wp : BitVec 64}
    (hw : WordAt st.data.dmem (f.p + BitVec.ofNat 64 576) 8 wp.toNat) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 99 st' ∧ reg st'.data .r13 = reg st.data .r13 ∧ reg st'.data .rcx = wp) :=
  stepAt_post (fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h3 .r13 (by decide), by
      rw [h2, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩)
    (load_cut (g := .rcx) hp hlib hnw (by decide) (by decide) ok98 ok98R rfl rfl
      (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) (by decide) hu hw.1)

/-- The generation's load at 76, into RAX. -/
theorem step76 {st : MachineState} (hu : PAt k f 76 st) (hmap : Mapped st.data.dmem (f.p + BitVec.ofNat 64 0) 8) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 77 st' ∧ reg st'.data .r13 = reg st.data .r13) :=
  stepAt_post (fun _ ⟨h1, _, h3, _⟩ ↦ ⟨h1, h3 .r13 (by decide)⟩)
    (load_cut (g := .rax) hp hlib hnw (by decide) (by decide) ok76 ok76R rfl rfl
      (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) (by decide) hu hmap)

/-- The generation's load at 103, into R12: R12 the generation on the view. -/
theorem step103 {st : MachineState} (hu : PAt k f 103 st) (hmap : Mapped st.data.dmem (f.p + BitVec.ofNat 64 0) 8) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 104 st' ∧ reg st'.data .r13 = reg st.data .r13 ∧
        reg st'.data .r12 = BitVec.ofNat 64 (wordOf st.data.dmem f.p 8)) :=
  stepAt_post (fun _ ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h3 .r13 (by decide), by rw [h2, BitVec.add_zero]⟩)
    (load_cut (g := .r12) hp hlib hnw (by decide) (by decide) ok103 ok103R rfl rfl
      (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) (by decide) hu hmap)

end LoadCuts

end

end ProverAsm.Threads.Pool
