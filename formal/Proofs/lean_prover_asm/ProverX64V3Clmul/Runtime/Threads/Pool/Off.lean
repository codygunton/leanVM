import ProverX64V3Clmul.Runtime.Threads.Pool.Position
import ProverX64V3Clmul.Runtime.Threads.Pool.Park
import ProverX64V3Clmul.Runtime.Threads.Start.After
import ProverX64V3Clmul.Runtime.Threads.Start.LibCall
import ProverX64V3Clmul.Runtime.Threads.Start.Count
import ProverX64V3Clmul.Runtime.Threads.Pool.Joins
import ProverX64V3Clmul.Runtime.Threads.Pool.Foot
import ProverX64V3Clmul.Runtime.BodyOff
import ProverAsm.Runtime.AtomicLoad
import ProverAsm.Heavy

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
- `StartOff`: the start's conclusion (`Start/Statement.lean`'s `StartSafeAt`, keeping bytes `F`) from the moment
  `n_s` the worker stands at `thread_start`'s entry, its loop RSP `sp0 − 376`, and no step of the worker before `n_s`.

The proofs: `park_back_r13`; `worker_off_start` and `worker_off_park`, the two cases of `WorkerHyp.off`; `start_buf`
and `park_buf`, the two cases of `OffBuf` (both by `bufIn_of_quiet`). The walks are `Pool/Park.lean`'s.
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

/-- **The worker's start** (`StartSafeAt`'s conclusion, keeping the bytes `F`): thread `i` takes no step before
`n_s`, and from `n_s` its start (entered with RSP `sp0`, its loop's RSP `sp0 − 376`), with the pool `p`, is safe up
to every later moment, keeping `F`. At `n_s` the worker stands at a place of its start (`Start.StartMid`: its entry is
one, and `StartSafe` goes on from any) or at its end (`startOff_end`). With `F` the pool's two words and the bytes
outside a set `B` (`StartSafe`'s premise: the start's writes `StartWr` in `B` and apart from the two words), its steps
buffer only bytes of `B` (`start_buf`). -/
def StartOff (r : Run (arch lib Call Spawn)) (F : BitVec 64 → Prop) (p : BitVec 64) (i : Nat) (sp0 tb wp t : BitVec 64)
    (x0 num : Nat) (n_s : Nat) : Prop :=
  (∀ m < n_s, ¬ Lift.IS r i m ∧ ∀ t', (r.s m).thr i = some t' → t'.mode = .run) ∧
    ∀ M, n_s ≤ M → Start.StartSafeAt r i n_s F sp0 tb p wp t x0 num M

/-- **`StartOff` up to `N`**: `StartSafeAt` asked only at the moments up to `N`. Inside the whole pool's induction
(`Pool/Table.lean`) the start's rely is known only up to the induction's moment, so only this much of `StartOff`. -/
def StartOffTo (r : Run (arch lib Call Spawn)) (F : BitVec 64 → Prop) (p : BitVec 64) (i : Nat) (sp0 tb wp t : BitVec 64)
    (x0 num n_s N : Nat) : Prop :=
  (∀ m < n_s, ¬ Lift.IS r i m ∧ ∀ t', (r.s m).thr i = some t' → t'.mode = .run) ∧
    ∀ M, n_s ≤ M → M ≤ N → Start.StartSafeAt r i n_s F sp0 tb p wp t x0 num M

/-- `StartOff` gives `StartOffTo` at every `N`. -/
theorem StartOff.to {r : Run (arch lib Call Spawn)} {F : BitVec 64 → Prop} {p : BitVec 64} {i : Nat}
    {sp0 tb wp t : BitVec 64} {x0 num n_s : Nat} (h : StartOff r F p i sp0 tb wp t x0 num n_s) (N : Nat) :
    StartOffTo r F p i sp0 tb wp t x0 num n_s N :=
  ⟨h.1, fun M h1 _ ↦ h.2 M h1⟩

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
theorem wsegL (hlib : LibOffProg lib) {k : Nat} (hp : Placed Closure0Closure1Closure12.code k) {tb sp : BitVec 64}
    {Lg : G → Prop} {F : BitVec 64 → Prop} (hF : ∀ q, F q → ¬ InRange (wframe sp) 80 q) {Q : MachineState → Prop}
    {s : MachineState} (h : Eventually (PAcc k sp) Q s) :
    Eventually (PStep lib Call Spawn k tb F sp Lg) Q s :=
  Eventually.of_imp (fun s _ hs ↦
    have ⟨j, h1, h2, h3, h4⟩ := hs.2
    ⟨Lift.stepAt_of_acc (fun _ _ h ↦ h) (fun _ _ _ _ h h₁ h₂ hag ↦ Lift.ag_resp h h₁ h₂ hag)
      (fun _ h ↦ DrainWalk.mem_bytesOf h) hF (by rw [h1]; exact hlib _ k j hp h4) hs.1, j, h1, h2, h3⟩) h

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
    (hlib : LibOffProg lib) (hnw : NoWrap f.p poolBytes)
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
  (hlib : LibOffProg lib) (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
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

/-- **A load through `r + o`** at place `j` of the parking path, which writes nothing (`acc_nowr`, the walk from
`tAtRo`): a step within equality to `j + 1` and the walk's state, keeping any `F`, the loaded bytes included. -/
theorem accRo_cut {j : Nat} {r : Reg64} {n : Nat} {o : Int} {S' S'' : Sym.SState}
    (hj : DrainWalk.oneStep Closure0Closure1Closure12.code j (tAt r n o) S' = true)
    (hj' : DrainWalk.oneStep Closure0Closure1Closure12.code j (tAtRo r n o) S'' = true) (hk : accOk S' n = true)
    {st : MachineState} (hu : PAt k f j st) {a : BitVec 64} (ha : reg st.data r = a + BitVec.ofInt 64 (-o))
    (hA : AccOk f (fun _ ↦ False) st.data.dmem a n) (hn : n < 2 ^ 64) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f (j + 1) st' ∧ Sym.Match (envA st.data a n) S' st'.data) := by
  have hst : st = ⟨st.data, Host.addrOf (k + j)⟩ := by rw [← hu.pc]
  have h := acc_at (k := k) hp hj ha hA.1 hA.2.1 hn
  have h' := acc_nowr (k := k) hp hj' ha hA.1 hA.2.1
  rw [← hst] at h h'
  refine stepAt_eq (wl := []) (Rd := fun q ↦ InRange a n q ∧ True) (Wr := fun q ↦ InRange a n q ∧ False)
    (fun _ h ↦ h.2.elim) (fun _ _ h ↦ h.2)
    (by rw [hu.pc]; exact nolib_of_oneStep hp hlib hj) ?_
  exact Kraken.Effects.AllAcc.post (fun st' ⟨⟨hs, hpc⟩, _⟩ ↦
    ⟨acc_pat (m := st.data) (pc := st.pc) hu.pk hu.rsp hs hk hA.1 hA.2.1 hA.2.2.1 hnf hpc, hs⟩)
    (DrainWalk.allAcc_and h h')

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
      (∀ g, calleeSaved g = true → reg st'.data g = reg s.data g) ∧
      ∀ q, InRange (wframe f.sp) 80 q → st'.data.dmem.get? q = s.data.dmem.get? q) := by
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
      fun g hg ↦ hsv.1 g hg, fun q hf ↦ (hso q fun hq ↦ ?_).trans (hd q (stackR_of hnf (.inr hf)))⟩
    all_goals
      rcases hq with (hq | hq) | hq | hq
      · have : InRange (rspOf s.data - BitVec.ofNat 64 rt.budget) rt.budget q := hq
        rw [hrsp] at this
        unfold InRange at *; bv_omega
      · exact hq
      · exact (hLg _ hg).2 q (stackR_of hnf (.inr hf)) hq
      · exact (hLg _ hg).2 q (stackR_of hnf (.inr hf)) hq

end


/-! ## The futex wait -/

/-- **Another thread's step leaves thread `i` as it is**, in any mode, but that a wake may wake it or find it off
the queue (it runs again at its wait); and its buffer. -/
theorem others_keep_any {S S' : Sys MachineState DataMem Ent G} {i j : Nat} {t : Thr MachineState}
    (hs : Step (arch lib Call Spawn) j S S') (hji : j ≠ i) (ht : S.thr i = some t) :
    (S'.thr i = some t ∨ ((∃ a, t.mode = .asleep a) ∧ S'.thr i = some { t with mode := .woken }) ∨
      ((∃ a, t.mode = .asleep a) ∧ S'.thr i = some { t with mode := .run })) ∧ S'.buf i = S.buf i := by
  have hij : i ≠ j := fun h => hji h.symm
  cases hs with
  | exec => simp [Sys.set, hij, ht]
  | execD => simp [Sys.set, hij, ht]
  | sleep => simp [Sys.set, hij, ht]
  | spurious => simp [Sys.set, hij, ht]
  | resume => simp [Sys.set, hij, ht]
  | wake W R _ _ _ _ _ _ hW hR _ =>
    by_cases hw : W i
    · obtain ⟨t', ht', hm⟩ := hW i hw
      rw [ht] at ht'; cases ht'
      exact ⟨.inr (.inl ⟨⟨_, hm⟩, by simp [hij, hw, ht]⟩), rfl⟩
    · by_cases hrr : R i
      · obtain ⟨⟨t', ht', hm⟩, -⟩ := hR i hrr
        rw [ht] at ht'; cases ht'
        exact ⟨.inr (.inr ⟨⟨_, hm⟩, by simp [hij, hw, hrr, ht]⟩), rfl⟩
      · simp [hij, hw, hrr, ht]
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
      hw.2.2.2.2.2.2.1, fun g'' st' hr _ es' hes ↦ by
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
  | wake W R ht' _ _ hw =>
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
    PAt k f 174 l ∧ (∀ r, calleeSaved r = true → reg l.data r = reg s.data r) ∧
      ∀ q, InRange (wframe f.sp) 80 q → l.data.dmem.get? q = s.data.dmem.get? q := by
  obtain ⟨hpc, hr8, hso, hsv, -, hdf, -⟩ := hret
  refine ⟨ret_pat hc hpk hpc hr8 (fun r hr ↦ hsv.1 r hr) hdf hso fun q hq hf ↦ ?_, fun r hr ↦ hsv.1 r hr,
    fun q hf ↦ hso q fun hq ↦ ?_⟩
  all_goals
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
def CutRegs (f : PF) (cur wp tb off : BitVec 64) (j : Nat) (st : MachineState) : Prop :=
  match j with
  | 75 => reg st.data .r13 = f.w64 ∧ reg st.data .rax = wp ∧ reg st.data .rdx = f.q56
  | 80 => reg st.data .r13 = f.w64 ∧ reg st.data .rax = f.cura
  | 83 => reg st.data .r13 = f.w64 ∧ reg st.data .r12 = cur + 16#64
  | 86 => reg st.data .r13 = f.w64 ∧ reg st.data .r12 = cur
  | 89 => reg st.data .r12 = cur
  | 102 => reg st.data .r13 = f.w64 ∧ reg st.data .rcx = wp ∧ reg st.data .rsi = f.q56
  | 154 => reg st.data .r12 = cur ∧ reg st.data .r13 = cur + 40#64
  | 160 => reg st.data .r12 = cur ∧ reg st.data .r13 = cur + 40#64 ∧ Z24 f st.data.dmem
  | 177 => reg st.data .r12 = cur ∧ reg st.data .r13 = cur + 40#64 ∧ Z24 f st.data.dmem ∧
      reg st.data .rax = tb + off
  | j => j ∈ [69, 72, 76, 95, 98, 103] ∧ reg st.data .r13 = f.w64

/-- **The cuts of the parking path where it holds its clone of the `Thread`**: after the count's `lock incq` (83) and
up to its `lock decq` (89): the parker's `lock decl` (86), the count's `lock decq` (89), and the parker's wait loop
(154, 160, 177; its futex and `errno` calls hold it too). -/
def heldJ (j : Nat) : Bool := j == 86 || j == 89 || j == 154 || j == 160 || j == 177

/-- **Where a run of the parking path stops**, at the state `st`, the parking at `n₀`, by `m`, `h` whether the path
holds its clone of the `Thread` there (`heldJ`): a cut with its registers, the calls of `__errno_location` and of
the futex with their data (held), a stop entry, the `ud2`, or back at 66 (R13 the remembered generation) or at 195
(R12 other than R13; not held), R12 a generation read on the view since `n₀` unless `pre`: a path from a parking in
the run has `pre := False`; one re-based at a window's start, whose load on the way back may lie before the new
moment `0`, has `pre := True`. -/
inductive PT (r : Run (arch lib Call Spawn)) (i k : Nat) (f : PF) (cur wp tb off : BitVec 64) (h : Bool) (pre : Prop)
    (n₀ m : Nat) (st : MachineState) : Prop
  | cut (j : Nat) : PAt k f j st → CutRegs f cur wp tb off j st → heldJ j = h →
      PT r i k f cur wp tb off h pre n₀ m st
  | ecall : PCall k f.sp (Kraken.label! "__errno_location") 177 st → PK f st → reg st.data .r12 = cur →
      reg st.data .r13 = cur + 40#64 → Z24 f st.data.dmem → h = true → PT r i k f cur wp tb off h pre n₀ m st
  | fut : PCall k f.sp (Kraken.label! "syscall") 174 st → PK f st → reg st.data .r12 = cur →
      reg st.data .r13 = cur + 40#64 → WaitArgs st.data → Z24 f st.data.dmem → h = true →
      PT r i k f cur wp tb off h pre n₀ m st
  | stop : AtStop st → PT r i k f cur wp tb off h pre n₀ m st
  | ud2 : st.pc = Host.addrOf (k + 283) → PT r i k f cur wp tb off h pre n₀ m st
  | back66 : PAt k f 66 st → reg st.data .r13 = f.w64 → h = false → PT r i k f cur wp tb off h pre n₀ m st
  | back195 : PAt k f 195 st → reg st.data .r13 = f.w64 → reg st.data .r12 ≠ reg st.data .r13 →
      (pre ∨ ∃ l, n₀ ≤ l ∧ l < m ∧
        reg st.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) f.p 8)) →
      h = false → PT r i k f cur wp tb off h pre n₀ m st

theorem PT.mono {r : Run (arch lib Call Spawn)} {i : Nat} {cur wp tb off : BitVec 64} {h : Bool} {pre : Prop}
    {n₀ m m' : Nat} (hm : m ≤ m') {st : MachineState} :
    PT r i k f cur wp tb off h pre n₀ m st → PT r i k f cur wp tb off h pre n₀ m' st
  | .cut j h1 h2 h3 => .cut j h1 h2 h3
  | .ecall h1 h2 h3 h4 h5 h6 => .ecall h1 h2 h3 h4 h5 h6
  | .fut h1 h2 h3 h4 h5 h6 h7 => .fut h1 h2 h3 h4 h5 h6 h7
  | .stop h => .stop h
  | .ud2 h => .ud2 h
  | .back66 h1 h2 h3 => .back66 h1 h2 h3
  | .back195 h1 h2 h3 h4 h7 => .back195 h1 h2 h3 (h4.imp id fun ⟨l, h4, _, h6⟩ ↦ ⟨l, h4, by omega, h6⟩) h7

end Pos

/-! ## From each step's end to the next stop of the parking path -/

section Chain
variable {k : Nat} {f : PF} {r : Run (arch lib Call Spawn)} {i : Nat} {cur wp tb off : BitVec 64} {pre : Prop}
  {n₀ m : Nat} (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
include hp hnw

omit hp hnw in
theorem panic_stop {st : MachineState} {j : Nat} (h : PCall k f.sp panicL j st) : AtStop st :=
  ⟨"_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check", by simp [stopEntries], h.1⟩

/-- After the length's load (70). -/
theorem chain70 {u : MachineState} (hu : PAt k f 70 u) (h13 : reg u.data .r13 = f.w64) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 72 h1 ⟨by decide, h2.trans h13⟩ rfl)
    fun h ↦ .stop (panic_stop h)) (prun70 hp hnw hu)

/-- After the array's load (73). -/
theorem chain73 {u : MachineState} (hu : PAt k f 73 u) (h13 : reg u.data .r13 = f.w64)
    (hax : reg u.data .rax = wp) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ ↦ .cut 75 h1 ⟨h2.trans h13, h3.trans hax, h4⟩ rfl)
    (prun73 hp hnw hu)

/-- After the generation's load (77). -/
theorem chain77 {u : MachineState} (hu : PAt k f 77 u) (h13 : reg u.data .r13 = f.w64) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 95 h1 ⟨by decide, h2.trans h13⟩ rfl)
    fun ⟨h1, h2, h3⟩ ↦ .cut 80 h1 ⟨h2.trans h13, h3⟩ rfl) (prun77 hp hnw hu)

/-- After `CURRENT`'s load (81), `CURRENT` the `Thread` plus 16, above 2. -/
theorem chain81 {u : MachineState} (hu : PAt k f 81 u) (h13 : reg u.data .r13 = f.w64)
    (h12 : reg u.data .r12 = cur + 16#64) (h2 : 2 < (cur + 16#64).toNat) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ .cut 83 h1 ⟨h3.trans h13, h2.trans h12⟩ rfl)
    (prun81 hp hnw hu (by rw [h12]; exact h2))

/-- After the count's `lock incq` (84): the clone held. -/
theorem chain84 {u : MachineState} (hu : PAt k f 84 u) (h13 : reg u.data .r13 = f.w64)
    (h12 : reg u.data .r12 = cur + 16#64) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off true pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun h ↦ .ud2 h.pc)
    fun ⟨h1, h2, h3⟩ ↦ .cut 86 h1 ⟨h3.trans h13, h2⟩ rfl) (prun84 hp hnw hu h12)

/-- After the parker's `lock decl` (87). -/
theorem chain87 {u : MachineState} (hu : PAt k f 87 u) (h12 : reg u.data .r12 = cur) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off true pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim
    (fun ⟨h1, h2, h3, h4⟩ ↦ .cut 160 h1 ⟨h2.trans h12, by rw [h3, h12], h4⟩ rfl)
    fun ⟨h1, h2⟩ ↦ .cut 89 h1 (h2.trans h12) rfl) (prun87 hp hnw hu)

/-- After the count's `lock decq` (90), ZF clear (the count was not 1): the clone dropped. -/
theorem chain90 {u : MachineState} (hu : PAt k f 90 u) (hz : u.data.status.zf = false) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 95 h1 ⟨by decide, h2⟩ rfl)
    fun h ↦ absurd (h.symm.trans hz) (by decide)) (prun90 hp hnw hu)

/-- After the length's load (96). -/
theorem chain96 {u : MachineState} (hu : PAt k f 96 u) (h13 : reg u.data .r13 = f.w64) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 98 h1 ⟨by decide, h2.trans h13⟩ rfl)
    fun h ↦ .stop (panic_stop h)) (prun96 hp hnw hu)

/-- After the array's load (99). -/
theorem chain99 {u : MachineState} (hu : PAt k f 99 u) (h13 : reg u.data .r13 = f.w64)
    (hcx : reg u.data .rcx = wp) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h4⟩ ↦ .cut 102 h1 ⟨h2.trans h13, h3.trans hcx, h4⟩ rfl)
    (prun99 hp hnw hu)

/-- After the generation's load on the way back (104), R12 the generation read at `l`. -/
theorem chain104 {u : MachineState} (hu : PAt k f 104 u) (h13 : reg u.data .r13 = f.w64) {l : Nat}
    (hl : n₀ ≤ l ∧ l < m)
    (h12 : reg u.data .r12 = BitVec.ofNat 64 (wordOf ((r.s l).view (arch lib Call Spawn) i) f.p 8)) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off false pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3⟩ ↦ h3.elim (fun ⟨h4, _⟩ ↦ .back66 h4 (h2.trans h13) rfl)
    fun ⟨h4, h5⟩ ↦ .back195 h4 (h2.trans h13) (by rw [h1, h2]; exact h5) (.inr ⟨l, hl.1, hl.2, h1.trans h12⟩)
      rfl)
    (prun104 hp hnw hu)

/-- After the parker's `lock cmpxchgl` (155). -/
theorem chain155 {u : MachineState} (hu : PAt k f 155 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off true pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ .cut 89 h1 (h2.trans h12) rfl)
    fun ⟨h1, h2, h3, h4⟩ ↦ .cut 160 h1 ⟨h2.trans h12, h3.trans h13, h4⟩ rfl) (prun155 hp hnw hu)

/-- After the parker's load (161). -/
theorem chain161 {u : MachineState} (hu : PAt k f 161 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) (hz : Z24 f u.data.dmem) (ha : (cur + 40#64).toNat % 4 = 0) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off true pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ .cut 154 h1 ⟨h2.trans h12, h3.trans h13⟩ rfl)
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ .fut h1 h2 (h3.trans h12) (h4.trans h13) h5 h6 rfl)
    (prun161 hp hnw hu hz (by rw [h13]; exact ha))

/-- After the futex returns (174). -/
theorem chain174 {u : MachineState} (hu : PAt k f 174 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) (hz : Z24 f u.data.dmem) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off true pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ .cut 154 h1 ⟨h2.trans h12, h3.trans h13⟩ rfl)
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ .ecall h1 h2 (h3.trans h12) (h4.trans h13) h5 rfl) (prun174 hp hnw hu hz)

/-- After `errno`'s load (178). -/
theorem chain178 {u : MachineState} (hu : PAt k f 178 u) (h12 : reg u.data .r12 = cur)
    (h13 : reg u.data .r13 = cur + 40#64) (hz : Z24 f u.data.dmem) :
    Eventually (PAcc k f.sp) (PT r i k f cur wp tb off true pre n₀ m) u :=
  eventually_weaken _ _ _ _ (fun _ h ↦ h.elim
    (fun ⟨h1, h2, h3, h4⟩ ↦ .cut 160 h1 ⟨h2.trans h12, h3.trans h13, h4⟩ rfl)
    fun ⟨h1, h2, h3⟩ ↦ .cut 154 h1 ⟨h2.trans h12, h3.trans h13⟩ rfl) (prun178 hp hnw hu hz)

end Chain

/-! ## Each access cut's step, with the registers the next run needs -/

section Cuts
variable {k : Nat} {f : PF} (hp : Placed Closure0Closure1Closure12.code k)
  (hlib : LibOffProg lib) (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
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

/-- `CURRENT`'s load (80), `CURRENT` the `Thread` plus 16. It writes nothing, so it keeps any `F`, `CURRENT`
included. -/
theorem step80 {st : MachineState} (hu : PAt k f 80 st) (hr : CutRegs f cur wp tb' off 80 st)
    (hA : AccOk f (fun _ ↦ False) st.data.dmem f.cura 8) (hw : WordAt st.data.dmem f.cura 8 (cur + 16#64).toNat) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg st
      (fun st' ↦ PAt k f 81 st' ∧ reg st'.data .r13 = f.w64 ∧ reg st'.data .r12 = cur + 16#64) :=
  stepAt_post (fun _ ⟨h1, hs⟩ ↦ ⟨h1, (hs.regs .r13 _ rfl).trans hr.1, by
      refine (hs.regs .r12 _ rfl).trans ?_
      rw [show (Sym.load 0 0 8).eval (envA st.data f.cura 8) = _ from Start.load_frame hA.1 (Nat.le_refl _),
        BitVec.add_zero, hw.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩)
    (accRo_cut hp hlib hnf ok80 ok80R (by decide +kernel) hu (by rw [hr.2]; simp) hA (by decide))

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
    (fun hl ↦ hlib _ k 154 hp (List.getElem?_eq_some_iff.mp casPD_at).1 (hu.pc ▸ hl))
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
  (hlib : LibOffProg lib) (hnw : NoWrap f.p poolBytes)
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

/-! ## The addresses of the way back -/

section Addr
variable {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)

/-- Directive `j` of the loop is an instruction. -/
def instrAtP (j : Nat) : Bool :=
  match Closure0Closure1Closure12.code[j]? with
  | some (.instr _) => true
  | _ => false

/-- Directive `j` of the loop is a label. -/
def labelAtP (j : Nat) : Bool :=
  match Closure0Closure1Closure12.code[j]? with
  | some (.label _) => true
  | _ => false

/-- **A directive of positive size parts two addresses**: at `z`, with `x ≤ z < y`. -/
theorem addr_ne_between {x z y : Nat} (hz : 0 < Host.layout.size z) (h1 : x ≤ z) (h2 : z < y) :
    Host.addrOf x ≠ Host.addrOf y := fun e ↦ by
  obtain ⟨d, hd⟩ : ∃ d, Host.prog[z]? = some d := by
    cases hd : Host.prog[z]? with
    | some d => exact ⟨d, rfl⟩
    | none => simp [Kraken.Layout.size, hd] at hz
  have hc : Host.exe.program[z]? = some {directive := d, size := Host.layout.size z} := by
    rw [Host.exe_getElem?, hd]; rfl
  have h0 := Host.sizeBefore_eq_of_addrOf_eq e
  have m1 := Host.exe.sizeBefore_mono h1
  have m2 := Host.exe.sizeBefore_mono (Nat.le_succ z)
  have m3 := Host.exe.sizeBefore_mono (Nat.succ_le_of_lt h2)
  grind

include hp

theorem size_of_instr {j : Nat} (h : instrAtP j = true) : 0 < Host.layout.size (k + j) := by
  unfold instrAtP at h
  split at h
  · next i hi => exact NativeRustcX64.Sym.instr_size_pos (hp.1.getElem?_of hi rfl)
  · cases h

theorem addr_of_label {j : Nat} (h : labelAtP j = true) : Host.addrOf (k + (j + 1)) = Host.addrOf (k + j) := by
  unfold labelAtP at h
  split at h
  · next l hl =>
    rw [← Nat.add_assoc]
    exact ProverAsm.Runtime.addrOf_label (hp.1.getElem?_of hl rfl)
  · cases h

/-- The places of the way back, 55, 66 and 195: at the addresses of the instructions 56, 67 and 195. -/
def BackPc (k : Nat) (pc : Int64) : Prop :=
  pc = Host.addrOf (k + 55) ∨ pc = Host.addrOf (k + 66) ∨ pc = Host.addrOf (k + 195)

omit hp in
theorem backPc_of {r : Run (arch lib Call Spawn)} {i m : Nat} (h : Back k r i m) :
    ∃ t, (r.s m).thr i = some t ∧ BackPc k t.st.pc := h

/-- **A directive of positive size other than 56, 67 and 195 is at no place of the way back.** -/
theorem not_back_of_size {j : Nat} (hz : 0 < Host.layout.size (k + j)) (hj : j ≠ 56 ∧ j ≠ 67 ∧ j ≠ 195) :
    ¬ BackPc k (Host.addrOf (k + j)) := by
  have e55 := addr_of_label hp (j := 55) (by decide +kernel)
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  have z56 := size_of_instr hp (j := 56) (by decide +kernel)
  have z67 := size_of_instr hp (j := 67) (by decide +kernel)
  have z195 := size_of_instr hp (j := 195) (by decide +kernel)
  rintro (h | h | h)
  · exact hj.1 (by have := addr_unique hz z56 (h.trans e55.symm); omega)
  · exact hj.2.1 (by have := addr_unique hz z67 (h.trans e66.symm); omega)
  · exact hj.2.2 (by have := addr_unique hz z195 h; omega)

/-- The place 66 is not 55. -/
theorem back66_ne55 : Host.addrOf (k + 66) ≠ Host.addrOf (k + 55) := fun h ↦ by
  have e55 := addr_of_label hp (j := 55) (by decide +kernel)
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  have := addr_unique (size_of_instr hp (j := 67) (by decide +kernel))
    (size_of_instr hp (j := 56) (by decide +kernel)) (e66.trans (h.trans e55.symm))
  omega

/-- The place 66 is not 195. -/
theorem back66_ne : Host.addrOf (k + 66) ≠ Host.addrOf (k + 195) := fun h ↦ by
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  have := addr_unique (size_of_instr hp (j := 67) (by decide +kernel))
    (size_of_instr hp (j := 195) (by decide +kernel)) (e66.trans h)
  omega

/-- **No place of the C library is a place of the way back.** -/
theorem not_back_lib (hlib : LibOffProg lib) {pc : Int64} (hl : lib pc) :
    ¬ BackPc k pc := by
  have key : ∀ j, j < Closure0Closure1Closure12.code.length → ¬ lib (Host.addrOf (k + j)) :=
    fun j hj ↦ hlib _ k j hp hj
  have e55 := addr_of_label hp (j := 55) (by decide +kernel)
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  rintro (h | h | h)
  · exact key 56 (by decide +kernel) (e55 ▸ h ▸ hl)
  · exact key 67 (by decide +kernel) (e66 ▸ h ▸ hl)
  · exact key 195 (by decide +kernel) (h ▸ hl)

/-- **No stop entry is a place of the way back**, no other label being at a stop entry (`LabelsAlone`). -/
theorem not_back_stop (hs : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) {st : MachineState} (h : AtStop st) :
    ¬ BackPc k st.pc := by
  obtain ⟨l, hl, hpc⟩ := h
  have hl' : l ∈ ProverX64V3Clmul.DispKit.stopLabels := List.mem_append_left _ hl
  have off : ∀ j, j < 283 → 0 < Host.layout.size (k + j) → Host.addrOf (k + j) ≠ Kraken.label! l := fun j hj hz ↦
    ProverX64V3Clmul.DispKit.off_stops hs (by decide +kernel) (n := 283) (by decide +kernel) hp ⟨j, hj, hz, rfl⟩ l hl'
  have e55 := addr_of_label hp (j := 55) (by decide +kernel)
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  rintro (h | h | h)
  · exact off 56 (by decide) (size_of_instr hp (by decide +kernel)) (e55.trans (h.symm.trans hpc))
  · exact off 67 (by decide) (size_of_instr hp (by decide +kernel)) (e66.trans (h.symm.trans hpc))
  · exact off 195 (by decide) (size_of_instr hp (by decide +kernel)) (h.symm.trans hpc)

/-- **No directive of a function apart from the loop is at a place of the way back**: the function `G` placed at
`b`, neither text having the other's entry label (`apart`, a check of the kernel). -/
theorem not_back_apart {G : List Directive} {b j : Nat} (hG : Placed G b)
    (hap : NativeRustcX64.apart Closure0Closure1Closure12.code G = true) (hj : j < G.length) :
    ¬ BackPc k (Host.addrOf (b + j)) := by
  have hz1 := size_of_instr hp (j := 1) (by decide +kernel)
  have hne := NativeRustcX64.off_of_apart hp hG hap hj
  -- before the loop, its instruction 1 parts the addresses; in it, `apart`; after it, the instruction `c`
  have key : ∀ c, c < Closure0Closure1Closure12.code.length → 2 ≤ c → 0 < Host.layout.size (k + c) →
      Host.addrOf (b + j) ≠ Host.addrOf (k + c) := by
    intro c hc h2 hzc e
    rcases Nat.lt_or_ge (b + j) k with hlt | hge
    · exact addr_ne_between hz1 (by omega) (by omega) e
    · rcases Nat.lt_or_ge (b + j) (k + Closure0Closure1Closure12.code.length) with hin | hout
      · exact hne (b + j - k) (by omega) (by omega)
      · exact addr_ne_between hzc (Nat.le_refl _) (by omega) e.symm
  have e55 := addr_of_label hp (j := 55) (by decide +kernel)
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  rintro (h | h | h)
  · exact key 56 (by decide +kernel) (by decide) (size_of_instr hp (by decide +kernel)) (h.trans e55.symm)
  · exact key 67 (by decide +kernel) (by decide) (size_of_instr hp (by decide +kernel)) (h.trans e66.symm)
  · exact key 195 (by decide +kernel) (by decide) (size_of_instr hp (by decide +kernel)) h

/-- **The loop's head on a worker's start** (`HeadPath`: before 51, or 240-282) is at no place of the way back. -/
theorem not_back_head {j : Nat} (hj : Start.HeadPath j) : ¬ BackPc k (Host.addrOf (k + j)) := by
  have z51 := size_of_instr hp (j := 51) (by decide +kernel)
  have e55 := addr_of_label hp (j := 55) (by decide +kernel)
  have e66 := addr_of_label hp (j := 66) (by decide +kernel)
  -- before 51, the instruction 51 parts the addresses; from 240 on, the place itself
  have key : ∀ c, 56 ≤ c → c ≤ 195 → 0 < Host.layout.size (k + c) → Host.addrOf (k + j) ≠ Host.addrOf (k + c) := by
    intro c h1 h2 hzc e
    rcases hj with hj | hj
    · exact addr_ne_between z51 (by omega) (by omega) e
    · exact addr_ne_between hzc (Nat.le_refl _) (by omega) e.symm
  rintro (h | h | h)
  · exact key 56 (by decide) (by decide) (size_of_instr hp (by decide +kernel)) (h.trans e55.symm)
  · exact key 67 (by decide) (by decide) (size_of_instr hp (by decide +kernel)) (h.trans e66.symm)
  · exact key 195 (by decide) (by decide) (size_of_instr hp (by decide +kernel)) h

/-- **A state of a parking segment is at no place of the way back.** -/
theorem not_back_nb {s : MachineState} (h : NB k s) : ¬ BackPc k s.pc := by
  obtain ⟨j, hpc, hz, hj⟩ := h
  rw [hpc]
  exact not_back_of_size hp hz ⟨fun e ↦ hj (by subst e; decide), fun e ↦ hj (by subst e; decide),
    fun e ↦ hj (by subst e; decide)⟩

end Addr

/-! ## The places of the parking path, moved to another view that holds the frame -/

section Move
variable {k : Nat} {f : PF} {cur wp tb off : BitVec 64}

omit [Host] in
theorem z24_move {d d' : DataMem} (hfr : ∀ q, InRange (wframe f.sp) 80 q → d'.get? q = d.get? q)
    (h : Z24 f d) : Z24 f d' := by
  unfold Z24 at *
  rw [hfr _ (DrainWalk.in_lt (a := wframe f.sp) (i := 32) (by decide) (by decide))]
  exact h

theorem pat_move {j : Nat} {st : MachineState} {d : DataMem} (h : PAt k f j st)
    (hfr : ∀ q, InRange (wframe f.sp) 80 q → d.get? q = st.data.dmem.get? q) : PAt k f j (view st d) :=
  ⟨h.pc, h.rsp, pk_of_same h.pk rfl rfl rfl rfl fun j hj ↦ hfr _ (DrainWalk.in_lt hj (by decide))⟩

omit [Host] in
theorem cutRegs_move {j : Nat} {st : MachineState} {d : DataMem} (hz : Z24 f st.data.dmem → Z24 f d)
    (h : CutRegs f cur wp tb off j st) : CutRegs f cur wp tb off j (view st d) := by
  revert h
  unfold CutRegs
  split <;> intro h
  all_goals first | exact h | exact ⟨h.1, h.2.1, hz h.2.2⟩ | exact ⟨h.1, h.2.1, hz h.2.2.1, h.2.2.2⟩

omit [Host] in
theorem cutRegs_mem {j : Nat} {st : MachineState} (h : CutRegs f cur wp tb off j st) :
    j = 69 ∨ j = 72 ∨ j = 75 ∨ j = 76 ∨ j = 80 ∨ j = 83 ∨ j = 86 ∨ j = 89 ∨ j = 95 ∨ j = 98 ∨ j = 102 ∨
      j = 103 ∨ j = 154 ∨ j = 160 ∨ j = 177 := by
  revert h
  unfold CutRegs
  split <;> intro h
  all_goals first | omega | (obtain ⟨h1, -⟩ := h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; omega)

omit [Host] in
theorem waitArgs_move {st : MachineState} {d : DataMem} (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
    (hrsp : rspOf st.data = f.sp - 8#64) (hfr : ∀ q, InRange (wframe f.sp) 80 q → d.get? q = st.data.dmem.get? q)
    (h : WaitArgs st.data) : WaitArgs (view st d).data := by
  have hin : ∀ j < 8, InRange (wframe f.sp) 80 (rspOf st.data + 8#64 + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hrsp]; unfold InRange; simp only [wframe] at hnf ⊢; bv_omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · show (d.get? (rspOf st.data + 8#64 + BitVec.ofNat 64 j)).isSome
    rw [hfr _ (hin j hj)]
    exact h5 j hj
  · show d.get? (rspOf st.data + 8#64 + BitVec.ofNat 64 j) = _
    rw [hfr _ (hin j (by omega))]
    exact h6 j hj

/-- **A place of the parking path stays one on a view that holds the frame.** -/
theorem pt_move {r : Run (arch lib Call Spawn)} {i n₀ m : Nat} {h : Bool} {pre : Prop}
    (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64)
    {st : MachineState} {d : DataMem} (hfr : ∀ q, InRange (wframe f.sp) 80 q → d.get? q = st.data.dmem.get? q) :
    PT r i k f cur wp tb off h pre n₀ m st → PT r i k f cur wp tb off h pre n₀ m (view st d)
  | .cut j h1 h2 h3 => .cut j (pat_move h1 hfr) (cutRegs_move (z24_move hfr) h2) h3
  | .ecall h1 h2 h3 h4 h5 h6 => .ecall (pcall_view h1 h2 hfr).1 (pcall_view h1 h2 hfr).2 h3 h4 (z24_move hfr h5) h6
  | .fut h1 h2 h3 h4 h5 h6 h7 => .fut (pcall_view h1 h2 hfr).1 (pcall_view h1 h2 hfr).2 h3 h4
      (waitArgs_move hnf h1.2.2.1 hfr h5) (z24_move hfr h6) h7
  | .stop h => .stop h
  | .ud2 h => .ud2 h
  | .back66 h1 h2 h3 => .back66 (pat_move h1 hfr) h2 h3
  | .back195 h1 h2 h3 h4 h5 => .back195 (pat_move h1 hfr) h2 h3 h4 h5

end Move

/-! ## Where a worker stands on its parking path, in the run -/

/-- Thread `i`'s view at `m`. -/
noncomputable abbrev Vw (r : Run (arch lib Call Spawn)) (i m : Nat) : DataMem := (r.s m).view (arch lib Call Spawn) i

variable (Call) in
/-- **What the parking path at `k` needs**, worker `i` parking with the data `f`, its `Thread` `cur`, the workers'
array `wp`, its thread block `tb` (`errno` at `tb + off`), its steps keeping `F`: the library's contracts and places;
the loop frame not wrapping, mapped and kept by the others (`frame`); the pool's length, array and generation mapped,
`CURRENT` the `Thread` plus 16 (above 2); each access of the path (the flag, `CURRENT`, the count, the parker,
`errno`) mapped, not wrapping, apart from the frame and from `F` (`AccOk`); the parker 4-aligned; the stack budget
below the frame mapped; the library's states in `ParkLg`; `F` none of the stack; no label at a stop entry
(`LabelsAlone`). The `Thread`'s count (K7): at the parking a base `x` of at least 2 (the array's handle and
`CURRENT`'s reference) with room below `2 ^ 63` (`cnt0`); no other move changes it (`kc`, K3); the library owns none
of it (`cown`, K4); it is apart from the path's other accesses and its stack (`capart`, layout). The path's own
`lock incq` (83) and `lock decq` (89) are then its only changes, so along the path it is `x`, plus 1 while the path
holds its clone (`Cnt`, `PPos`).

`CURRENT` and the count are asked only from the parking's moment `n₀` on: before its own start a worker has no
`CURRENT` (its thread-locals are fresh, `CURRENT` is `0`) and no handle in the workers' array (its count is `1`), and
a worker may start inside the run. The frame kept by the others (`frame`), the array word (`arr`) and the count kept
by the others (`kc`) are asked only at moves before the first stop entry of a worker of the `T` threads
(`NoStopBefore`): they come from the other threads' footprints, which the pool's invariant gives only before the
first stop; nothing is said after it. So are the mappings and the accesses' conditions (`mapF`, `len`, `gen`, `a*`,
`stk`, at moments before the first stop: K2, `Pool/Mapped.lean`). `CURRENT` holds the `Thread` plus 16 at the parking
(`cura0`), the others keep it from there before the first stop (`kcur`), and the path's own steps keep it: it is in
`F` (`curF`), the library owns none of it (`curown`), and the path only loads it (`step80`, `aCura` asks no `F` off
it). The rest holds at every moment. What comes from the other threads' footprints is asked only up to the horizon
`N` too: the moves of the others at `m` (`frame`, `kc`, `kcur`) for `m < N`, the array word at `m`, which the moves
before `m` keep, for `m ≤ N`. The pool's joint induction over time knows the footprints only below the move `N` it is
at; the path's step at `N` itself needs only the latter (`park_quiet` for `m ≤ N`, `park_run` for `m < N`). -/
structure ParkHyp (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (f : PF) (rt : Runtime)
    (cur wp tb off : BitVec 64) (F : BitVec 64 → Prop) (n₀ T N : Nat) : Prop where
  hp : Placed Closure0Closure1Closure12.code k
  hlib : LibOffProg lib
  hsys : lib (Kraken.label! "syscall")
  herr : lib (Kraken.label! "__errno_location")
  hne : Kraken.label! "__errno_location" ≠ Kraken.label! "syscall"
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  hns : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
    st.pc ≠ Kraken.label! "syscall" ∧ st.pc ≠ Kraken.label! "__errno_location"
  FC : FutexCalls rt Call off
  EC : ErrnoCalls rt Call off
  stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels
  nwP : NoWrap f.p poolBytes
  nwF : (wframe f.sp).toNat + 80 ≤ 2 ^ 64
  mapF : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wframe f.sp) 80
  frame : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m → RW f.sp (Vw r i m) (Vw r i (m + 1))
  lg : ∀ m, ParkLg Call f rt tb off (r.s m).lib
  fF : ∀ q, F q → ¬ StackR f rt q
  len : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (f.p + BitVec.ofNat 64 584) 8
  gen : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (f.p + BitVec.ofNat 64 0) 8
  arr : ∀ m, NoStopBefore r T (m + 1) → m ≤ N → WordAt (Vw r i m) (f.p + BitVec.ofNat 64 576) 8 wp.toNat
  cura0 : WordAt (Vw r i n₀) f.cura 8 (cur + 16#64).toNat
  kcur : ∀ m, n₀ ≤ m → NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
    Lift.Keeps (InRange f.cura 8) (Vw r i m) (Vw r i (m + 1))
  curF : ∀ q, InRange f.cura 8 q → F q
  curown : ∀ m q, InRange f.cura 8 q → ¬ Call.own (r.s m).lib q
  cur2 : 2 < (cur + 16#64).toNat
  cnt0 : ∃ x, WordAt (Vw r i n₀) cur 8 x ∧ 2 ≤ x ∧ x + 2 < 2 ^ 63
  kc : ∀ m, n₀ ≤ m → NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
    Lift.Keeps (InRange cur 8) (Vw r i m) (Vw r i (m + 1))
  cown : ∀ m q, InRange cur 8 q → ¬ Call.own (r.s m).lib q
  capart : ∀ q, InRange cur 8 q → ¬ InRange (wp + f.q56 * 8#64 + 16#64) 1 q ∧ ¬ InRange f.cura 8 q ∧
    ¬ InRange (cur + 40#64) 4 q ∧ ¬ InRange (tb + off) 4 q ∧ ¬ StackR f rt q
  aFlag : ∀ m, NoStopBefore r T m → AccOk f F (Vw r i m) (wp + f.q56 * 8#64 + 16#64) 1
  aCura : ∀ m, NoStopBefore r T m → AccOk f (fun _ ↦ False) (Vw r i m) f.cura 8
  aCount : ∀ m, NoStopBefore r T m → AccOk f F (Vw r i m) cur 8
  aPark : ∀ m, NoStopBefore r T m → AccOk f F (Vw r i m) (cur + 40#64) 4
  aErrno : ∀ m, NoStopBefore r T m → AccOk f F (Vw r i m) (tb + off) 4
  palign : (cur + 40#64).toNat % 4 = 0
  stk : ∀ m, NoStopBefore r T m → Mapped (Vw r i m) (wframe f.sp - BitVec.ofNat 64 rt.budget) rt.budget
  al : f.sp.toNat % 16 = 0
  nb : rt.budget ≤ (wframe f.sp).toNat

/-- The futex call's place with its data. -/
def FutAt (k : Nat) (f : PF) (cur : BitVec 64) (st : MachineState) : Prop :=
  PCall k f.sp (Kraken.label! "syscall") 174 st ∧ PK f st ∧ reg st.data .r12 = cur ∧
    reg st.data .r13 = cur + 40#64 ∧ WaitArgs st.data ∧ Z24 f st.data.dmem

/-- The bytes the path's steps keep but at the count's two accesses: `F` and the `Thread`'s count. -/
def FC (F : BitVec 64 → Prop) (cur q : BitVec 64) : Prop := F q ∨ InRange cur 8 q

/-- **The `Thread`'s count on worker `i`'s view at `m`**: the base `x` (the array's handle, `CURRENT`'s reference),
plus 1 if the parking path holds its clone (`h`: after its `lock incq` at 83, up to its `lock decq` at 89). -/
def Cnt (r : Run (arch lib Call Spawn)) (i : Nat) (cur : BitVec 64) (x : Nat) (h : Bool) (m : Nat) : Prop :=
  WordAt (Vw r i m) cur 8 (x + h.toNat)

/-- **Where worker `i` stands at `m` on the parking path from `n₀`**, the count's base `x`: in a segment on the way
to a place `PT`; at a place `PT`, running; or at the futex wait, asleep or woken, its buffer empty. Each with
whether the path holds its clone (`h`; at the wait it does) and the count at `x` plus that (`Cnt`). A segment's
steps keep the count (`FC`). `pre` is `PT`'s: `False` from a parking in the run, `True` re-based at a window's
start. -/
inductive PPos (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (f : PF) (rt : Runtime) (cur wp tb off : BitVec 64)
    (F : BitVec 64 → Prop) (x : Nat) (pre : Prop) (n₀ m : Nat) : Prop
  | seg (h : Bool) (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → t.tb = tb → Lift.At (RW f.sp) t (Vw r i m) s →
      PStep lib Call Spawn k tb (FC F cur) f.sp (ParkLg Call f rt tb off) s mid →
      (∀ s', mid s' → Eventually (PStep lib Call Spawn k tb (FC F cur) f.sp (ParkLg Call f rt tb off))
        (PT r i k f cur wp tb off h pre n₀ m) s') → Cnt r i cur x h m → PPos k r i f rt cur wp tb off F x pre n₀ m
  | here (h : Bool) (t : Thr MachineState) : (r.s m).thr i = some t → t.mode = .run → t.tb = tb →
      PT r i k f cur wp tb off h pre n₀ m (view t.st (Vw r i m)) → Cnt r i cur x h m →
      PPos k r i f rt cur wp tb off F x pre n₀ m
  | wait (t : Thr MachineState) : (r.s m).thr i = some t → (t.mode = .woken ∨ ∃ a, t.mode = .asleep a) →
      t.tb = tb → (r.s m).buf i = [] → FutAt k f cur (view t.st (Vw r i m)) → Cnt r i cur x true m →
      PPos k r i f rt cur wp tb off F x pre n₀ m

/-- **A step quiet on `F` is quiet on less.** -/
theorem quietAt_anti {r : Run (arch lib Call Spawn)} {i j : Nat} {F F' : BitVec 64 → Prop} (hF : ∀ q, F' q → F q)
    (h : Lift.QuietAt r i F j) : Lift.QuietAt r i F' j :=
  ⟨fun q hq ↦ h.1 q ⟨hF q hq.1, hq.2⟩, fun e he ↦ (h.2 e he).imp id fun h' y hy hy' ↦ h' y hy (hF _ hy')⟩

omit [Host] in
open Kraken.X64 in
theorem code83 : Closure0Closure1Closure12.code[83]? = some ⸨dir| lock incq -16(%r12) ⸩ := by heavy_decide
omit [Host] in
open Kraken.X64 in
theorem code89 : Closure0Closure1Closure12.code[89]? = some ⸨dir| lock decq (%r12) ⸩ := by heavy_decide

omit [Host] in
/-- The parking path's `lock incq` of the count (83): its value one more, its flags those `cnt_inc` reads. -/
theorem incStep83 : Start.IncStep Closure0Closure1Closure12.code 83 .r12 16 :=
  ⟨⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩, rfl, rfl, rfl⟩

omit [Host] in
/-- The parking path's `lock decq` of the count (89): its value one less, its ZF the one `cnt_dec` reads. -/
theorem decStep89 : Start.DecStep Closure0Closure1Closure12.code 89 .r12 0 :=
  ⟨⟨rfl, rfl, rfl, fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr⟩, rfl⟩

section Steps
variable {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime} {cur wp tb off : BitVec 64}
  {F : BitVec 64 → Prop} {n₀ T N x : Nat} {pre : Prop} (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
include H

omit H in
theorem view_nil {S : Sys MachineState DataMem Ent G} (hb : S.buf i = []) :
    S.view (arch lib Call Spawn) i = S.mem := by
  simp [Sys.view, Arch.view, hb]

omit H in
/-- **A move that is not a step of thread `i`** leaves it as it is, but that a wake may wake it or find it off the
queue, and does not grow its buffer. -/
theorem idle_keeps {m : Nat} (hn : ¬ Lift.IS r i m) {t : Thr MachineState} (ht : (r.s m).thr i = some t) :
    ((r.s (m + 1)).thr i = some t ∨ ((∃ a, t.mode = .asleep a) ∧ (r.s (m + 1)).thr i = some { t with mode := .woken }) ∨
      ((∃ a, t.mode = .asleep a) ∧ (r.s (m + 1)).thr i = some { t with mode := .run })) ∧
      ((r.s m).buf i = [] → (r.s (m + 1)).buf i = []) := by
  refine ⟨?_, fun hb ↦ Lift.size_eq_zero (Nat.le_zero.1 (by
    have := (Lift.not_step_keeps r hn).1; rw [hb] at this; exact this))⟩
  rcases r.next m with hst | hfl | ⟨-, -, he⟩
  · by_cases hw : r.who m = i
    · exact absurd ⟨hw, hw ▸ hst⟩ hn
    · exact (others_keep_any hst hw ht).1
  · exact .inl (by rw [Lift.flush_thr hfl]; exact ht)
  · exact .inl (by rw [he]; exact ht)

omit [Host] H in
theorem frame_of_rw {d d' : DataMem} (h : RW f.sp d d') : ∀ q, InRange (wframe f.sp) 80 q → d'.get? q = d.get? q :=
  fun q hq ↦ (h q (.inl hq)).symm

omit H in
/-- A count that a move keeps stays. -/
theorem cnt_keep {h : Bool} {m : Nat} (hc : Cnt r i cur x h m)
    (hk : Lift.Keeps (InRange cur 8) (Vw r i m) (Vw r i (m + 1))) : Cnt r i cur x h (m + 1) :=
  WordAt.of_agree hc fun j hj ↦ hk _ (LibcWitness.inRange_ofNat hj (by decide))

/-- **A step of worker `i` quiet on `FC F cur` keeps the count** (the library owns none of it, `cown`). -/
theorem keeps_of_quiet {m : Nat} (hq : Lift.QuietAt r i (FC F cur) m) :
    Lift.Keeps (InRange cur 8) (Vw r i m) (Vw r i (m + 1)) :=
  fun q hq' ↦ hq.1 q ⟨.inr hq', H.cown _ q hq'⟩

omit H in
theorem quiet_fc {m : Nat} (hq : Lift.QuietAt r i (FC F cur) m) : Lift.QuietAt r i F m :=
  quietAt_anti (fun _ h ↦ .inl h) hq

/-- `FC F cur` holds no byte of the stack. -/
theorem fc_stack {q : BitVec 64} (hq : FC F cur q) : ¬ StackR f rt q :=
  hq.elim (H.fF q) fun h ↦ (H.capart q h).2.2.2.2

/-- **`CURRENT` at `m + 1`**, from `CURRENT` at `m` (`n₀ ≤ m`, before the first stop): a step of the worker quiet on
`F` keeps it (`curF`, `curown`), another move by `kcur`. -/
theorem cur_next {m : Nat} (hm : n₀ ≤ m) (hN : NoStopBefore r T (m + 1)) (hmN : m < N)
    (hq : Lift.IS r i m → Lift.QuietAt r i F m) (hc : WordAt (Vw r i m) f.cura 8 (cur + 16#64).toNat) :
    WordAt (Vw r i (m + 1)) f.cura 8 (cur + 16#64).toNat := by
  have hk : Lift.Keeps (InRange f.cura 8) (Vw r i m) (Vw r i (m + 1)) := by
    by_cases hIS : Lift.IS r i m
    · exact fun q hq' ↦ (hq hIS).1 q ⟨H.curF q hq', H.curown _ q hq'⟩
    · exact H.kcur m hm hN hmN hIS
  exact WordAt.of_agree hc fun j hj ↦ hk _ (LibcWitness.inRange_ofNat hj (by decide))

omit [Host] H in
/-- An access off the count keeps its conditions with the count. -/
theorem accOk_fc {d : DataMem} {a : BitVec 64} {n : Nat} (hA : AccOk f F d a n)
    (hc : ∀ q, InRange cur 8 q → ¬ InRange a n q) : AccOk f (FC F cur) d a n :=
  ⟨hA.1, hA.2.1, hA.2.2.1, fun q hq ↦ hq.elim (hA.2.2.2 q) (hc q)⟩

theorem wseg' {h : Bool} {u : MachineState} {m : Nat}
    (he : Eventually (PAcc k f.sp) (PT r i k f cur wp tb off h pre n₀ m) u) :
    Eventually (PStep lib Call Spawn k tb (FC F cur) f.sp (ParkLg Call f rt tb off))
      (PT r i k f cur wp tb off h pre n₀ m) u :=
  wsegL H.hlib H.hp (fun _ hF hq ↦ fc_stack H hF (stackR_of H.nwF (.inr hq))) he

/-- **Ready from a state on the way** to a place of the parking path, with the count there. -/
theorem ready_p {h : Bool} {m : Nat} {t : Thr MachineState} {u : MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run) (htb : t.tb = tb) (hat : Lift.At (RW f.sp) t (Vw r i m) u)
    (he : Eventually (PStep lib Call Spawn k tb (FC F cur) f.sp (ParkLg Call f rt tb off))
      (PT r i k f cur wp tb off h pre n₀ m) u) (hc : Cnt r i cur x h m) :
    PPos k r i f rt cur wp tb off F x pre n₀ m := by
  cases he with
  | step _ mid hs hrest => exact .seg h t u mid ht hr htb hat hs hrest hc
  | done _ hq =>
    refine .here h t ht hr htb ?_ hc
    have hv : view t.st (Vw r i m) = view u (Vw r i m) := hat.1
    rw [hv]
    exact pt_move H.nwF (frame_of_rw hat.2) hq

/-- **After a step within equality on the view** from the worker's own state, quiet on `F'`, to a state from which
the frame runs reach a place: given the count after it, the worker stands somewhere. -/
theorem after_eq {F' : BitVec 64 → Prop} {h : Bool} {m : Nat} {t : Thr MachineState}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run) (htb : t.tb = tb) (hIS : Lift.IS r i m)
    {Q : MachineState → Prop}
    (hs : Lift.StepAt lib Call Spawn tb F' (fun d₁ d₂ ↦ d₂ = d₁) (ParkLg Call f rt tb off) (view t.st (Vw r i m)) Q)
    (hQ : ∀ u, Q u → Eventually (PAcc k f.sp) (PT r i k f cur wp tb off h pre n₀ (m + 1)) u) :
    Lift.QuietAt r i F' m ∧ (Cnt r i cur x h (m + 1) → PPos k r i f rt cur wp tb off F x pre n₀ (m + 1)) := by
  subst htb
  obtain ⟨hq, l, m₁, hl, hmid, hat, -⟩ :=
    stepAt_runL (s := view t.st (Vw r i m)) (R := fun d₁ d₂ ↦ d₂ = d₁) H.hsys H.hsp ht hr ⟨rfl, rfl⟩ hs hIS (H.lg _) (H.lg _)
  exact ⟨hq, ready_p H hl hr rfl ⟨hat.1, fun q _ ↦ (congrArg (fun d ↦ d.get? q) hat.2).symm⟩ (wseg' H (hQ _ hmid))⟩

/-- **A step quiet on `FC F cur`** to a place with the same clone: quiet on `F`, the count kept. -/
theorem after_keep {h : Bool} {m : Nat} (hc : Cnt r i cur x h m)
    (hs : Lift.QuietAt r i (FC F cur) m ∧
      (Cnt r i cur x h (m + 1) → PPos k r i f rt cur wp tb off F x pre n₀ (m + 1))) :
    Lift.QuietAt r i F m ∧ PPos k r i f rt cur wp tb off F x pre n₀ (m + 1) :=
  ⟨quiet_fc hs.1, hs.2 (cnt_keep hc (keeps_of_quiet H hs.1))⟩

/-- **The step at a cut**, with the count: its `lock incq` (83) takes the clone and adds 1, its `lock decq` (89)
drops it and takes 1 (from `x + 1 ≥ 3`, so no `drop_slow`); every other step keeps the count (`FC`). -/
theorem cut_step {h : Bool} {m : Nat} (hm : n₀ ≤ m) (hN : NoStopBefore r T (m + 1)) (hmN : m ≤ N) (hx : 2 ≤ x)
    (hx63 : x + 2 < 2 ^ 63) (hcur : WordAt (Vw r i m) f.cura 8 (cur + 16#64).toNat) {t : Thr MachineState}
    (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (htb : t.tb = tb) (hIS : Lift.IS r i m) {j : Nat} (h1 : PAt k f j (view t.st (Vw r i m)))
    (h2 : CutRegs f cur wp tb off j (view t.st (Vw r i m))) (hj : heldJ j = h) (hc : Cnt r i cur x h m) :
    Lift.QuietAt r i F m ∧ PPos k r i f rt cur wp tb off F x pre n₀ (m + 1) := by
  have hp := H.hp
  have hnf := H.nwF
  have hN' : NoStopBefore r T m := fun x hx ↦ hN x (by omega)
  subst hj
  rcases cutRegs_mem h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact after_keep H hc (after_eq (F' := FC F cur) H ht hr htb hIS
      (stepLen hp H.hlib H.nwP (.inl rfl) h1 (H.len m hN')) fun u ⟨hu, h13⟩ ↦ chain70 hp hnf hu (h13.trans h2.2))
  · exact after_keep H hc (after_eq (F' := FC F cur) H ht hr htb hIS (step72 hp H.hlib H.nwP h1 (H.arr m hN hmN))
      fun u ⟨hu, h13, hax⟩ ↦ chain73 hp hnf hu (h13.trans h2.2) hax)
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step75 hp H.hlib hnf h1 h2 (accOk_fc (H.aFlag m hN') fun q hq ↦ (H.capart q hq).1))
      fun u ⟨hu, h13⟩ ↦ .done _ (.cut 76 hu ⟨by decide, h13⟩ rfl))
  · exact after_keep H hc (after_eq (F' := FC F cur) H ht hr htb hIS (step76 hp H.hlib H.nwP h1 (H.gen m hN'))
      fun u ⟨hu, h13⟩ ↦ chain77 hp hnf hu (h13.trans h2.2))
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step80 hp H.hlib hnf h1 h2 (H.aCura m hN') hcur)
      fun u ⟨hu, h13, h12⟩ ↦ chain81 hp hnf hu h13 h12 H.cur2)
  · -- 83: the count's `lock incq`, the clone taken
    obtain ⟨hq, hP⟩ := after_eq (F' := F) H ht hr htb hIS (step83 hp H.hlib hnf h1 h2 (H.aCount m hN'))
      fun u ⟨hu, h13, h12⟩ ↦ chain84 hp hnf hu h13 h12
    refine ⟨hq, hP ?_⟩
    obtain ⟨hb0, hb1, l, -, -, -, hfl, hw, -⟩ := Start.rmw_mem H.hsys H.hsp H.hlib.instr hp code83 incStep83.1 hIS.2 ht hr
      h1.pc (by rw [show BitVec.ofInt 64 16 = 16#64 by decide]; exact h2.2) (H.aCount m hN').1 (H.aCount m hN').2.1
    have hx0 : WordAt (r.s m).mem cur 8 x := by
      rw [← view_nil (lib := lib) (Call := Call) (Spawn := Spawn) hb0]; exact hc
    obtain ⟨hv, -, -⟩ := Start.cnt_inc (m := { t.st.data with dmem := (r.s m).mem }) hx0 (by omega)
      incStep83.2.1 incStep83.2.2.1 incStep83.2.2.2 hfl
    show WordAt (Vw r i (m + 1)) cur 8 (x + 1)
    rw [show Vw r i (m + 1) = (r.s (m + 1)).mem from view_nil hb1, ← hv]
    exact hw
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step86 hp H.hlib hnf h1 h2 (accOk_fc (H.aPark m hN') fun q hq ↦ (H.capart q hq).2.2.1))
      fun u ⟨hu, h12⟩ ↦ chain87 hp hnf hu h12)
  · -- 89: the count's `lock decq`, the clone dropped
    obtain ⟨hq, hP⟩ := after_eq (F' := F) H ht hr htb hIS
      (step89 hp H.hlib hnf h1 h2 (H.aCount m hN') hc (by show 2 ≤ x + 1; omega))
      fun u ⟨hu, hz⟩ ↦ chain90 hp hnf hu hz
    refine ⟨hq, hP ?_⟩
    obtain ⟨hb0, hb1, l, -, -, -, hfl, hw, -⟩ := Start.rmw_mem H.hsys H.hsp H.hlib.instr hp code89 decStep89.1 hIS.2 ht hr
      h1.pc (by rw [show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]; exact h2) (H.aCount m hN').1
      (H.aCount m hN').2.1
    have hx0 : WordAt (r.s m).mem cur 8 (x + 1) := by
      rw [← view_nil (lib := lib) (Call := Call) (Spawn := Spawn) hb0]; exact hc
    obtain ⟨hv, -⟩ := Start.cnt_dec (m := { t.st.data with dmem := (r.s m).mem }) hx0 (by omega) decStep89.2 hfl
    rw [Nat.add_sub_cancel] at hv
    show WordAt (Vw r i (m + 1)) cur 8 x
    rw [show Vw r i (m + 1) = (r.s (m + 1)).mem from view_nil hb1, ← hv]
    exact hw
  · exact after_keep H hc (after_eq (F' := FC F cur) H ht hr htb hIS
      (stepLen hp H.hlib H.nwP (.inr rfl) h1 (H.len m hN')) fun u ⟨hu, h13⟩ ↦ chain96 hp hnf hu (h13.trans h2.2))
  · exact after_keep H hc (after_eq (F' := FC F cur) H ht hr htb hIS (step98 hp H.hlib H.nwP h1 (H.arr m hN hmN))
      fun u ⟨hu, h13, hcx⟩ ↦ chain99 hp hnf hu (h13.trans h2.2) hcx)
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step102 hp H.hlib hnf h1 h2 (accOk_fc (H.aFlag m hN') fun q hq ↦ (H.capart q hq).1))
      fun u ⟨hu, h13⟩ ↦ .done _ (.cut 103 hu ⟨by decide, h13⟩ rfl))
  · exact after_keep H hc (after_eq (F' := FC F cur) H ht hr htb hIS (step103 hp H.hlib H.nwP h1 (H.gen m hN'))
      fun u ⟨hu, h13, h12⟩ ↦ chain104 hp hnf hu (h13.trans h2.2) ⟨hm, Nat.lt_succ_self _⟩ h12)
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step154 hp H.hlib hnf h1 h2 (accOk_fc (H.aPark m hN') fun q hq ↦ (H.capart q hq).2.2.1))
      fun u ⟨hu, h12, h13⟩ ↦ chain155 hp hnf hu h12 h13)
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step160 hp H.hlib hnf h1 h2 (accOk_fc (H.aPark m hN') fun q hq ↦ (H.capart q hq).2.2.1))
      fun u ⟨hu, h12, h13, hz⟩ ↦ chain161 hp hnf hu h12 h13 hz H.palign)
  · exact after_keep H hc (after_eq H ht hr htb hIS
      (step177 hp H.hlib hnf h1 h2 (accOk_fc (H.aErrno m hN') fun q hq ↦ (H.capart q hq).2.2.2.1))
      fun u ⟨hu, h12, h13, hz⟩ ↦ chain178 hp hnf hu h12 h13 hz)

/-- **The call of `__errno_location`**, the clone held: the count kept. -/
theorem ecall_step {m : Nat} (hN : NoStopBefore r T m) {t : Thr MachineState} (ht : (r.s m).thr i = some t)
    (hr : t.mode = .run)
    (htb : t.tb = tb) (hIS : Lift.IS r i m)
    (h1 : PCall k f.sp (Kraken.label! "__errno_location") 177 (view t.st (Vw r i m)))
    (h2 : PK f (view t.st (Vw r i m))) (h3 : reg t.st.data .r12 = cur) (h4 : reg t.st.data .r13 = cur + 40#64)
    (h5 : Z24 f (Vw r i m)) (hc : Cnt r i cur x true m) :
    Lift.QuietAt r i F m ∧ PPos k r i f rt cur wp tb off F x pre n₀ (m + 1) := by
  subst htb
  have hs := errno_stepAt (Lg := ParkLg Call f rt t.tb off) (F := FC F cur) (tb := t.tb) H.EC H.herr H.hne h1 h2
    (fun _ _ _ _ _ _ _ hS ↦ (H.hns _ _ _ _ _ _ hS).2 h1.1) (fun g h ↦ ⟨h.1, fun q hq ↦ h.2 q (.inl hq)⟩)
    (H.stk m hN) H.al H.nb H.nwF (fun q hF hq ↦ fc_stack H hF (stackR_of H.nwF (.inl hq)))
  obtain ⟨hq, l, m₁, hl, ⟨hpa, hax, hcs, hfr⟩, hat, -⟩ :=
    stepAt_runL (s := view t.st (Vw r i m)) H.hsys H.hsp ht hr ⟨rfl, fun _ _ ↦ rfl⟩ hs hIS (H.lg _) (H.lg _)
  refine ⟨quiet_fc hq, .here true _ hl hr rfl ?_ (cnt_keep hc (keeps_of_quiet H hq))⟩
  have hv : view l (Vw r i (m + 1)) = view ⟨m₁, l.pc⟩ (Vw r i (m + 1)) := hat.1
  rw [hv]
  refine pt_move H.nwF (fun q hq ↦ hat.2 q (stackR_of H.nwF (.inr hq))) (PT.mono (Nat.le_succ m)
    (.cut 177 hpa ⟨(hcs .r12 rfl).trans h3, (hcs .r13 rfl).trans h4, ?_, hax⟩ rfl))
  unfold Z24 at *
  rw [hfr _ (DrainWalk.in_lt (a := wframe f.sp) (i := 32) (by decide) (by decide))]
  exact h5

omit [Host] H in
theorem apart_acc (hnf : (wframe f.sp).toNat + 80 ≤ 2 ^ 64) {a : BitVec 64} {n : Nat} {d : DataMem}
    (h : AccOk f F d a n) {q : BitVec 64} (hq : InRange a n q) : ¬ InRange (wframe f.sp) 80 q := by
  obtain ⟨-, hnw, hap, -⟩ := h
  unfold InRange at *
  rcases hap with h | h <;> bv_omega

/-- **A step at the futex wait**, the clone held: it sleeps, wakes for no reason, or returns to 174; the count kept. -/
theorem fut_step {m : Nat} (hN : NoStopBefore r T m) {t : Thr MachineState} (ht : (r.s m).thr i = some t)
    (hba : (∃ a, t.mode = .asleep a) → (r.s m).buf i = [])
    (htb : t.tb = tb) (hIS : Lift.IS r i m) (hfa : FutAt k f cur (view t.st (Vw r i m))) (hc : Cnt r i cur x true m) :
    Lift.QuietAt r i F m ∧ PPos k r i f rt cur wp tb off F x pre n₀ (m + 1) := by
  obtain ⟨hcl, hpk, h12, h13, hw, hz⟩ := hfa
  have hstep := futex_step H.hsys H.FC (fun _ _ _ _ _ _ h ↦ (H.hns _ _ _ _ _ _ h).1) ht hcl.1
    (BitVec.eq_of_toNat_eq hw.1) (BitVec.eq_of_toNat_eq hw.2.1) hw.2.2.2.1
    (fun hb ↦ by have e := view_nil (lib := lib) (Call := Call) (Spawn := Spawn) hb; rw [← e]; exact hw) hIS.2
  rcases hstep with ⟨a, -, hb, hS⟩ | ⟨a, ha, hS⟩ | ⟨-, hb, l, hS, hret⟩
  · -- asleep
    have h0 : (r.s m).view (arch lib Call Spawn) i = (r.s m).mem := view_nil hb
    have hv : (r.s (m + 1)).view (arch lib Call Spawn) i = (r.s m).view (arch lib Call Spawn) i := by
      rw [hS, view_nil (by simp [Sys.set]), h0]; rfl
    refine ⟨⟨fun q _ ↦ by rw [hv], fun e he ↦ by rw [hS] at he; simp [Sys.set] at he⟩,
      .wait { t with mode := .asleep a } (by rw [hS]; simp [Sys.set]) (.inr ⟨a, rfl⟩) htb (by rw [hS]; simp [Sys.set])
        ?_ ?_⟩
    · rw [show Vw r i (m + 1) = Vw r i m from hv]; exact ⟨hcl, hpk, h12, h13, hw, hz⟩
    · show WordAt (Vw r i (m + 1)) cur 8 _; rw [show Vw r i (m + 1) = Vw r i m from hv]; exact hc
  · -- woken
    have hb := hba ⟨a, ha⟩
    have h0 : (r.s m).view (arch lib Call Spawn) i = (r.s m).mem := view_nil hb
    have hv : (r.s (m + 1)).view (arch lib Call Spawn) i = (r.s m).view (arch lib Call Spawn) i := by
      rw [hS, view_nil (by simp [Sys.set, hb]), h0]; rfl
    refine ⟨⟨fun q _ ↦ by rw [hv], fun e he ↦ by rw [hS] at he; simp [Sys.set, hb] at he⟩,
      .wait { t with mode := .woken } (by rw [hS]; simp [Sys.set]) (.inl rfl) htb (by rw [hS]; simp [Sys.set, hb])
        ?_ ?_⟩
    · rw [show Vw r i (m + 1) = Vw r i m from hv]; exact ⟨hcl, hpk, h12, h13, hw, hz⟩
    · show WordAt (Vw r i (m + 1)) cur 8 _; rw [show Vw r i (m + 1) = Vw r i m from hv]; exact hc
  · -- back from the wait
    have hm : Vw r i m = (r.s m).mem := view_nil hb
    have hv : (r.s (m + 1)).view (arch lib Call Spawn) i = l.data.dmem := by
      rw [hS, view_nil (by simp [Sys.set])]; rfl
    have hc' : PCall k f.sp (Kraken.label! "syscall") 174 (view t.st (r.s m).mem) := hm ▸ hcl
    have hpk' : PK f (view t.st (r.s m).mem) := hm ▸ hpk
    have hz' : Z24 f (r.s m).mem := hm ▸ hz
    obtain ⟨hpa, hcs, hfr⟩ := fut_ret_pat hc' hpk' hret
      (fun q hq ↦ (H.lg m).2 q (.inl (stackR_of H.nwF (.inr hq))))
      (fun q hq ↦ apart_acc H.nwF (htb ▸ H.aErrno m hN) hq) H.nb H.nwF
    have hso := hret.2.2.1
    have hQ : Lift.QuietAt r i (FC F cur) m := by
      refine ⟨fun q ⟨hF, hown⟩ ↦ ?_, fun e he ↦ by rw [hS] at he; simp [Sys.set] at he⟩
      show Std.ExtHashMap.get? ((r.s (m + 1)).view (arch lib Call Spawn) i) q = Std.ExtHashMap.get? (Vw r i m) q
      rw [hv, hm]
      refine hso q ?_
      rintro ((hq | hq) | hq | hq)
      · have h1 : InRange (rspOf (view t.st (r.s m).mem).data - BitVec.ofNat 64 rt.budget) rt.budget q := hq
        rw [hc'.2.2.1] at h1
        exact fc_stack H hF (stackR_of H.nwF (.inl h1))
      · exact hF.elim (fun hF ↦ (H.aErrno m hN).2.2.2 q hF (htb ▸ hq))
          fun hF ↦ (H.capart q hF).2.2.2.1 (htb ▸ hq)
      · exact hown (by rw [hS]; exact hq)
      · exact hown (by rw [hS]; exact hq)
    refine ⟨quiet_fc hQ, ?_⟩
    have ht' : (r.s (m + 1)).thr i = some { t with st := l, mode := .run } := by rw [hS]; simp [Sys.set]
    refine ready_p H ht' rfl htb ⟨by show view l (Vw r i (m + 1)) = view l (Vw r i (m + 1)); rfl,
      fun q _ ↦ by show Std.ExtHashMap.get? l.data.dmem q = Std.ExtHashMap.get? ((r.s (m + 1)).view (arch lib Call Spawn) i) q; rw [hv]⟩
      (wseg' H (m := m + 1) ?_) (cnt_keep hc (keeps_of_quiet H hQ))
    refine chain174 H.hp H.nwF hpa ((hcs .r12 rfl).trans h12) ((hcs .r13 rfl).trans h13) ?_
    unfold Z24 at *
    rw [hfr _ (DrainWalk.in_lt (a := wframe f.sp) (i := 32) (by decide) (by decide))]
    exact hz'

omit H in
/-- **No step at the `ud2`.** -/
theorem no_step_at283 (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    {S S' : Sys MachineState DataMem Ent G} {t : Thr MachineState} (ht : S.thr i = some t) (hr : t.mode = .run)
    (hpc : t.st.pc = Host.addrOf (k + 283)) (hs : Step (arch lib Call Spawn) i S S') : False := by
  have hl : ¬ lib t.st.pc := fun hl ↦ hlib _ k 283 hp (by decide +kernel) (hpc ▸ hl)
  have hns : t.st.pc ≠ Kraken.label! "syscall" := fun e ↦ hl (e ▸ hsys)
  have hwt : (arch lib Call Spawn).wait t.st = none := by simp [arch, hns]
  have hwk : (arch lib Call Spawn).wake t.st = none := by simp [arch, hns]
  have hstep : ∀ {g d Q}, (arch lib Call Spawn).step t.tb g (t.st, d) Q → False := fun {g d Q} h ↦ by
    rcases h with ⟨h, -⟩ | ⟨-, h⟩
    · exact hl h
    · exact no_step_283 (s := view t.st d) hp hpc h
  cases hs with
  | exec ht' _ _ _ _ _ hm => rw [ht] at ht'; cases ht'; exact hstep hm.1
  | execD ht' _ _ _ _ _ hm => rw [ht] at ht'; cases ht'; exact hstep hm.1
  | sleep ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwt] at hw; cases hw
  | wake W R ht' _ _ hw => rw [ht] at ht'; cases ht'; rw [hwk] at hw; cases hw
  | spurious ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | resume ht' hm => rw [ht] at ht'; cases ht'; rw [hr] at hm; cases hm
  | spawn _ ht' _ _ _ hsp' => rw [ht] at ht'; cases ht'; exact hl (by have := hsp _ _ _ _ _ _ hsp'.1; exact this)

/-- **A step of the worker from where it stands**, no stop entry and no way back at `m`, before the first stop entry
of any worker, the count's base `x` at least 2 with room: quiet on `F`, and it stands somewhere after it. -/
theorem ppos_step {m : Nat} (hm : n₀ ≤ m) (hst : ¬ StopAt r i m) (hbk : ¬ Back k r i m)
    (hN : NoStopBefore r T (m + 1)) (hmN : m < N) (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63)
    (hcur : WordAt (Vw r i m) f.cura 8 (cur + 16#64).toNat)
    (h : PPos k r i f rt cur wp tb off F x pre n₀ m) :
    (Lift.IS r i m → Lift.QuietAt r i F m) ∧ PPos k r i f rt cur wp tb off F x pre n₀ (m + 1) := by
  cases h with
  | seg b t s mid ht hr htb hat hs hrest hc =>
    by_cases hIS : Lift.IS r i m
    · subst htb
      obtain ⟨hq, l, m₁, hl, hmid, hat', -⟩ := stepAt_runL H.hsys H.hsp ht hr hat hs.1 hIS (H.lg _) (H.lg _)
      exact ⟨fun _ ↦ quiet_fc hq, ready_p H hl hr rfl hat' (eventually_weaken _ _ _ _
        (fun _ h ↦ PT.mono (Nat.le_succ m) h) (hrest _ hmid)) (cnt_keep hc (keeps_of_quiet H hq))⟩
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨fun h ↦ absurd h hIS, .seg b t s mid ht' hr htb
        (Lift.At.move (R := RW f.sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (H.frame m hN hmN hIS)) hs
        (fun s' h ↦ eventually_weaken _ _ _ _ (fun _ h ↦ PT.mono (Nat.le_succ m) h) (hrest s' h))
        (cnt_keep hc (H.kc m hm hN hmN hIS))⟩
  | here b t ht hr htb hpt hc =>
    by_cases hIS : Lift.IS r i m
    · cases hpt with
      | cut j h1 h2 hj =>
        have h := cut_step (pre := pre) H hm hN hmN.le hx hx63 hcur ht hr htb hIS h1 h2 hj hc
        exact ⟨fun _ ↦ h.1, h.2⟩
      | ecall h1 h2 h3 h4 h5 hb =>
        subst hb
        have h := ecall_step (n₀ := n₀) (pre := pre) H (fun x hx ↦ hN x (by omega)) ht hr htb hIS h1 h2 h3 h4 h5
          hc
        exact ⟨fun _ ↦ h.1, h.2⟩
      | fut h1 h2 h3 h4 h5 h6 hb =>
        subst hb
        have h := fut_step (n₀ := n₀) (pre := pre) H (fun x hx ↦ hN x (by omega)) ht
          (fun ⟨_, ha⟩ ↦ by rw [hr] at ha; cases ha) htb hIS ⟨h1, h2, h3, h4, h5, h6⟩ hc
        exact ⟨fun _ ↦ h.1, h.2⟩
      | stop h => exact absurd ⟨t, ht, h⟩ hst
      | ud2 h => exact (no_step_at283 H.hp H.hlib H.hsys H.hsp ht hr h hIS.2).elim
      | back66 h1 _ _ => exact absurd ⟨t, ht, .inr (.inl h1.pc)⟩ hbk
      | back195 h1 _ _ _ _ => exact absurd ⟨t, ht, .inr (.inr h1.pc)⟩ hbk
    · have ht' := (Lift.not_step_keeps r hIS).2 t ht hr
      exact ⟨fun h ↦ absurd h hIS, .here b t ht' hr htb (PT.mono (Nat.le_succ m)
        (pt_move (st := view t.st (Vw r i m)) H.nwF (frame_of_rw (H.frame m hN hmN hIS)) hpt))
        (cnt_keep hc (H.kc m hm hN hmN hIS))⟩
  | wait t ht hmode htb hb hfa hc =>
    by_cases hIS : Lift.IS r i m
    · have h := fut_step (n₀ := n₀) (pre := pre) H (fun x hx ↦ hN x (by omega)) ht (fun _ ↦ hb) htb hIS hfa hc
      exact ⟨fun _ ↦ h.1, h.2⟩
    · obtain ⟨hk, hbk'⟩ := idle_keeps hIS ht
      have hfr := frame_of_rw (H.frame m hN hmN hIS)
      obtain ⟨hcl, hpk, h12, h13, hw, hz⟩ := hfa
      have hfa' : FutAt k f cur (view t.st (Vw r i (m + 1))) :=
        ⟨(pcall_view (d := Vw r i (m + 1)) hcl hpk hfr).1, (pcall_view (d := Vw r i (m + 1)) hcl hpk hfr).2, h12, h13,
          waitArgs_move (st := view t.st (Vw r i m)) H.nwF hcl.2.2.1 hfr hw, z24_move hfr hz⟩
      have hc' := cnt_keep hc (H.kc m hm hN hmN hIS)
      refine ⟨fun h ↦ absurd h hIS, ?_⟩
      rcases hk with hk | ⟨-, hk⟩ | ⟨-, hk⟩
      · exact .wait t hk hmode htb (hbk' hb) hfa' hc'
      · exact .wait _ hk (.inl rfl) htb (hbk' hb) hfa' hc'
      · obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hfa'
        exact .here true _ hk rfl htb (.fut a1 a2 a3 a4 a5 a6 rfl) hc'

/-- **A step of the worker from where it stands is quiet on `F`**, no stop entry and no way back at `m`, before the
first stop entry of any worker, up to the horizon (`m ≤ N`: a step of the worker's own needs no move of the others at
`m`). -/
theorem ppos_quiet {m : Nat} (hm : n₀ ≤ m) (hst : ¬ StopAt r i m) (hbk : ¬ Back k r i m)
    (hN : NoStopBefore r T (m + 1)) (hmN : m ≤ N) (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63)
    (hcur : WordAt (Vw r i m) f.cura 8 (cur + 16#64).toNat)
    (h : PPos k r i f rt cur wp tb off F x pre n₀ m) (hIS : Lift.IS r i m) : Lift.QuietAt r i F m := by
  cases h with
  | seg b t s mid ht hr htb hat hs hrest hc =>
    subst htb
    exact quiet_fc (stepAt_runL H.hsys H.hsp ht hr hat hs.1 hIS (H.lg _) (H.lg _)).1
  | here b t ht hr htb hpt hc =>
    cases hpt with
    | cut j h1 h2 hj => exact (cut_step (pre := pre) H hm hN hmN hx hx63 hcur ht hr htb hIS h1 h2 hj hc).1
    | ecall h1 h2 h3 h4 h5 hb =>
      subst hb
      exact (ecall_step (n₀ := n₀) (pre := pre) H (fun x hx ↦ hN x (by omega)) ht hr htb hIS h1 h2 h3 h4 h5
        hc).1
    | fut h1 h2 h3 h4 h5 h6 hb =>
      subst hb
      exact (fut_step (n₀ := n₀) (pre := pre) H (fun x hx ↦ hN x (by omega)) ht
        (fun ⟨_, ha⟩ ↦ by rw [hr] at ha; cases ha) htb hIS ⟨h1, h2, h3, h4, h5, h6⟩ hc).1
    | stop h => exact absurd ⟨t, ht, h⟩ hst
    | ud2 h => exact (no_step_at283 H.hp H.hlib H.hsys H.hsp ht hr h hIS.2).elim
    | back66 h1 _ _ => exact absurd ⟨t, ht, .inr (.inl h1.pc)⟩ hbk
    | back195 h1 _ _ _ _ => exact absurd ⟨t, ht, .inr (.inr h1.pc)⟩ hbk
  | wait t ht hmode htb hb hfa hc =>
    exact (fut_step (n₀ := n₀) (pre := pre) H (fun x hx ↦ hN x (by omega)) ht (fun _ ↦ hb) htb hIS hfa hc).1

/-- **Back at the way back** (55, 66 or 195): only at 66 or 195 as a place of the parking path, R13 the remembered
generation, at 195 R12 another generation, read on the view since `n₀` unless `pre`. -/
theorem ppos_back {m : Nat} (h : PPos k r i f rt cur wp tb off F x pre n₀ m) (hB : Back k r i m) :
    ∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧
      (PAt k f 66 (view t.st (Vw r i m)) ∨ PAt k f 195 (view t.st (Vw r i m))) ∧ reg t.st.data .r13 = f.w64 ∧
      (t.st.pc = Host.addrOf (k + 195) → reg t.st.data .r12 ≠ reg t.st.data .r13 ∧
        (pre ∨ ∃ l, n₀ ≤ l ∧ l < m ∧ reg t.st.data .r12 = BitVec.ofNat 64 (wordOf (Vw r i l) f.p 8))) := by
  obtain ⟨t', ht', hbp⟩ := hB
  have hbp : BackPc k t'.st.pc := hbp
  cases h with
  | seg _ t s mid ht hr htb hat hs _ _ =>
    rw [ht] at ht'; cases ht'
    exact absurd ((at_regs hat).1 ▸ hbp) (not_back_nb H.hp hs.2)
  | here _ t ht hr htb hpt _ =>
    rw [ht] at ht'; cases ht'
    cases hpt with
    | cut j h1 h2 _ =>
      exfalso
      have hpc : t'.st.pc = Host.addrOf (k + j) := h1.pc
      rw [hpc] at hbp
      rcases cutRegs_mem h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact not_back_of_size H.hp (size_of_instr H.hp (by decide +kernel)) (by decide) hbp
    | ecall h1 => exact absurd (h1.1 ▸ hbp) (not_back_lib H.hp H.hlib H.herr)
    | fut h1 => exact absurd (h1.1 ▸ hbp) (not_back_lib H.hp H.hlib H.hsys)
    | stop h => exact absurd hbp (not_back_stop H.hp H.stops h)
    | ud2 h =>
      have hpc : t'.st.pc = Host.addrOf (k + 283) := h
      rw [hpc] at hbp
      exact absurd hbp (not_back_of_size H.hp (size_of_instr H.hp (by decide +kernel)) (by decide))
    | back66 h1 h2 _ => exact ⟨t', ht, hr, .inl h1, h2, fun e ↦ absurd (h1.pc.symm.trans e) (back66_ne H.hp)⟩
    | back195 h1 h2 h3 h4 _ => exact ⟨t', ht, hr, .inr h1, h2, fun _ ↦ ⟨h3, h4⟩⟩
  | wait t ht _ _ _ hfa _ =>
    rw [ht] at ht'; cases ht'
    exact absurd (hfa.1.1 ▸ hbp) (not_back_lib H.hp H.hlib H.hsys)

/-- **Back at the way back, the count is its base**: at 66 and 195 the path holds no clone (`PT.back66`,
`PT.back195`), so the count is `x` (`Cnt … false`). -/
theorem ppos_back_cnt {m : Nat} (h : PPos k r i f rt cur wp tb off F x pre n₀ m) (hB : Back k r i m) :
    Cnt r i cur x false m := by
  obtain ⟨t', ht', hbp⟩ := hB
  have hbp : BackPc k t'.st.pc := hbp
  cases h with
  | seg _ t s mid ht hr htb hat hs _ _ =>
    rw [ht] at ht'; cases ht'
    exact absurd ((at_regs hat).1 ▸ hbp) (not_back_nb H.hp hs.2)
  | here hh t ht hr htb hpt hc =>
    rw [ht] at ht'; cases ht'
    cases hpt with
    | cut j h1 h2 _ =>
      exfalso
      have hpc : t'.st.pc = Host.addrOf (k + j) := h1.pc
      rw [hpc] at hbp
      rcases cutRegs_mem h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact not_back_of_size H.hp (size_of_instr H.hp (by decide +kernel)) (by decide) hbp
    | ecall h1 => exact absurd (h1.1 ▸ hbp) (not_back_lib H.hp H.hlib H.herr)
    | fut h1 => exact absurd (h1.1 ▸ hbp) (not_back_lib H.hp H.hlib H.hsys)
    | stop h => exact absurd hbp (not_back_stop H.hp H.stops h)
    | ud2 h =>
      have hpc : t'.st.pc = Host.addrOf (k + 283) := h
      rw [hpc] at hbp
      exact absurd hbp (not_back_of_size H.hp (size_of_instr H.hp (by decide +kernel)) (by decide))
    | back66 _ _ e => subst e; exact hc
    | back195 _ _ _ _ e => subst e; exact hc
  | wait t ht _ _ _ hfa _ =>
    rw [ht] at ht'; cases ht'
    exact absurd (hfa.1.1 ▸ hbp) (not_back_lib H.hp H.hlib H.hsys)

/-- **Along the parking path**: from the parking at `n₀`, while no stop entry and no way back, before the first stop
entry of any worker, below the horizon `N`, the worker stands somewhere, each of its steps quiet on `F`, `CURRENT`
the `Thread` plus 16. -/
theorem ppos_run (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63) (h0 : PPos k r i f rt cur wp tb off F x pre n₀ n₀) :
    ∀ d, (∀ m', n₀ ≤ m' → m' < n₀ + d → ¬ StopAt r i m' ∧ ¬ Back k r i m') → NoStopBefore r T (n₀ + d) →
      n₀ + d ≤ N → PPos k r i f rt cur wp tb off F x pre n₀ (n₀ + d) ∧
        (∀ m', n₀ ≤ m' → m' < n₀ + d → Lift.IS r i m' → Lift.QuietAt r i F m') ∧
        WordAt (Vw r i (n₀ + d)) f.cura 8 (cur + 16#64).toNat := by
  intro d
  induction d with
  | zero => exact fun _ _ _ ↦ ⟨h0, fun m' h1 h2 ↦ absurd h2 (by omega), H.cura0⟩
  | succ d ih =>
    intro hno hN hNN
    have hdN : n₀ + d < N := by omega
    obtain ⟨hp, hq, hc⟩ := ih (fun m' h1 h2 ↦ hno m' h1 (by omega)) (fun m' h ↦ hN m' (by omega)) hdN.le
    obtain ⟨hs, hb⟩ := hno (n₀ + d) (by omega) (by omega)
    obtain ⟨hq', hp'⟩ := ppos_step H (by omega) hs hb (fun m' h ↦ hN m' (by omega)) hdN hx hx63 hc hp
    refine ⟨hp', fun m' h1 h2 ↦ ?_, cur_next H (Nat.le_add_right n₀ d) (fun m' h ↦ hN m' (by omega)) hdN hq' hc⟩
    rcases Nat.lt_or_ge m' (n₀ + d) with h | h
    · exact hq m' h1 h
    · rw [show m' = n₀ + d by omega]; exact hq'

/-- **Along the parking path, quiet up to the horizon**: from `PPos` at `n₀` with no history, not at the way back
there, each step of the worker's up to every `m ≤ N` with no stop entry and no way back is quiet on `F`. -/
theorem ppos_quiet_run (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63) (h0 : PPos k r i f rt cur wp tb off F x pre n₀ n₀)
    (hb0 : ¬ Back k r i n₀) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m ≤ N → Lift.IS r i m → Lift.QuietAt r i F m := by
  intro m hm hbk hst hN hmN hIS
  have hbk' : ∀ m', n₀ ≤ m' → m' ≤ m → ¬ Back k r i m' := fun m' h1 h2 hb ↦ by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact hb0 hb
    · exact hbk m' e h2 hb
  obtain ⟨hpos, -, hc⟩ := ppos_run H hx hx63 h0 (m - n₀) (fun m' h1 h2 ↦ ⟨hst m' h1 (by omega),
    hbk' m' h1 (by omega)⟩) (fun m' h ↦ hN m' (by omega)) (by omega)
  rw [show n₀ + (m - n₀) = m by omega] at hpos hc
  exact ppos_quiet H hm (hst m hm (Nat.le_refl _)) (hbk' m hm (Nat.le_refl _)) hN hmN hx hx63 hc hpos hIS

end Steps

/-- **Where the parking path starts**: at the parking at `n₀`, a place of it (69) with the count's base `x` (the
count there), not at the way back. -/
theorem park_start {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13)
    (hN : NoStopBefore r T n₀) :
    ∃ x, 2 ≤ x ∧ x + 2 < 2 ^ 63 ∧ PPos k r i f rt cur wp tb off F x False n₀ n₀ ∧ Cnt r i cur x false n₀ ∧
      ¬ Back k r i n₀ := by
  obtain ⟨hpc, hrsp, h14, hbx, hbp, h64, h16, h56, hdf⟩ := hpark
  obtain ⟨x, hx0, hx, hx63⟩ := H.cnt0
  refine ⟨x, hx, hx63, .here false t₀ ht₀ hr₀ htb
    (.cut 69 ⟨hpc, hrsp, ⟨h14, hbx, hbp, hdf, H.mapF n₀ hN, h16, h56, hw ▸ h64⟩⟩ ⟨by decide, hw.symm⟩ rfl) hx0,
    hx0, fun ⟨t', ht', hb⟩ ↦ ?_⟩
  rw [ht₀] at ht'; cases ht'
  rw [hpc] at hb
  exact not_back_of_size H.hp (size_of_instr H.hp (by decide +kernel)) (by decide) hb

/-- **The parking path is quiet up to the horizon**: from the parking at `n₀`, each step of the worker's up to every
`m ≤ N` with no stop entry and no way back, before the first stop entry of any worker, keeps `F`. -/
theorem park_quiet {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      NoStopBefore r T (m + 1) → m ≤ N → Lift.IS r i m → Lift.QuietAt r i F m := by
  intro m hm hst hbk hN hmN
  obtain ⟨x, hx, hx63, h0, -, hb0⟩ := park_start H ht₀ hr₀ htb hpark hw fun x hx ↦ hN x (by omega)
  exact ppos_quiet_run H hx hx63 h0 hb0 m hm hbk hst hN hmN

/-- **The parking path from the parking at `n₀`** (`ParkAt`, the remembered generation `f.w64` R13 there), under
`ParkHyp`: up to every `m` with no stop entry and no way back, before the first stop entry of any worker, below the
horizon `N`, the worker's steps keep `F`, and it stands somewhere at `m + 1`, the count at its base from the parking
(`cnt0`) plus the clone it holds. -/
theorem park_run {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      NoStopBefore r T (m + 1) → m < N →
      (Lift.IS r i m → Lift.QuietAt r i F m) ∧ ∃ x, PPos k r i f rt cur wp tb off F x False n₀ (m + 1) := by
  intro m hm hst hbk hN hmN
  obtain ⟨x, hx, hx63, h0, -, hb0⟩ := park_start H ht₀ hr₀ htb hpark hw fun x hx ↦ hN x (by omega)
  obtain ⟨hpos, hq, -⟩ := ppos_run H hx hx63 h0 (m + 1 - n₀) (fun m' h1 h2 ↦ ⟨hst m' h1 (by omega), fun hb ↦ by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact hb0 hb
    · exact hbk m' e (by omega) hb⟩) (fun m' h ↦ hN m' (by omega)) (by omega)
  rw [show n₀ + (m + 1 - n₀) = m + 1 by omega] at hpos
  exact ⟨fun hIS ↦ hq m hm (by omega) hIS, x, hpos⟩

/-- **The parking path gives back** (`ParkBackAt`), from the parking at `n₀`, under `ParkHyp` with `F` holding the
generation, below the horizon `N`. -/
theorem park_back {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N) (hGF : ∀ q, InRange f.p 8 q → F q)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      NoStopBefore r T (m + 1) → m < N → ParkBackAt k r f i n₀ t₀ m := by
  intro m hm hst hbk hN hmN
  obtain ⟨hq, x, hpos⟩ := park_run H ht₀ hr₀ htb hpark hw m hm hst hbk hN hmN
  refine ⟨fun hIS ↦ (quietAt_anti hGF (hq hIS)).2, fun hB ↦ ?_⟩
  obtain ⟨t, ht, hr, hat, h13, h195⟩ := ppos_back H hpos hB
  have key : ∀ {j}, PAt k f j (view t.st (Vw r i (m + 1))) → rspOf t.st.data = f.sp ∧ PK f (view t.st (Vw r i (m + 1))) :=
    fun h ↦ ⟨h.rsp, h.pk⟩
  obtain ⟨hrsp', hpk⟩ := hat.elim key key
  obtain ⟨w16, w56, w64⟩ := hpk.fw
  refine ⟨t, ht, hr, hrsp', hpk.r14, hpk.rbx, hpk.rbp, hpk.df, h13.trans hw, w16, w56, hw ▸ w64, fun e ↦ ?_⟩
  obtain ⟨hne, hl⟩ := h195 e
  obtain ⟨l, hl1, hl2, hl⟩ := hl.resolve_left id
  exact ⟨hne, l, hl1, by omega, hl⟩

/-- **A place of the parking path gives back the count and `CURRENT`**: from `PPos` at `n₀` with no history, not at
the way back there, back at the way back at `m + 1` (no stop entry and no way back on the way, before the first stop,
below the horizon), the count is its base `x` (`ppos_back_cnt`) and `CURRENT` the `Thread` plus 16 (`ppos_run`). -/
theorem ppos_back_words {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N x : Nat} {pre : Prop}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N) (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63)
    (h0 : PPos k r i f rt cur wp tb off F x pre n₀ n₀) (hb0 : ¬ Back k r i n₀) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m < N → Back k r i (m + 1) →
      WordAt (Vw r i (m + 1)) cur 8 x ∧ WordAt (Vw r i (m + 1)) f.cura 8 (cur + 16#64).toNat := by
  intro m hm hbk hst hN hmN hB
  obtain ⟨hpos, -, hc⟩ := ppos_run H hx hx63 h0 (m + 1 - n₀) (fun m' h1 h2 ↦ ⟨hst m' h1 (by omega), fun hb ↦ by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact hb0 hb
    · exact hbk m' e (by omega) hb⟩) (fun m' h ↦ hN m' (by omega)) (by omega)
  rw [show n₀ + (m + 1 - n₀) = m + 1 by omega] at hpos hc
  exact ⟨by simpa [Cnt] using ppos_back_cnt H hpos hB, hc⟩

/-- **The words from `CURRENT` the `Thread` `cur` plus 16 and the count `x` at `cur`**, `cur + 16` being `cv`. -/
theorem xat_of {r : Run (arch lib Call Spawn)} {i m : Nat} {cura cur cv : BitVec 64} {x : Nat}
    (hcv : cur + 16#64 = cv) (hc : WordAt (Vw r i m) cura 8 (cur + 16#64).toNat) (hn : WordAt (Vw r i m) cur 8 x)
    (hx : 2 ≤ x) (hx63 : x + 3 < 2 ^ 63) : XAt r i cura cv m :=
  ⟨hcv ▸ hc, x, by rw [← hcv, BitVec.add_sub_cancel]; exact hn, hx, hx63⟩

/-- **The words at a parking name its `Thread`**: `CURRENT` there holding both `cv` and `cur + 16` (`ParkHyp`'s
`cura0`), `cv` is `cur + 16`. -/
theorem cv_of_park {r : Run (arch lib Call Spawn)} {i n : Nat} {cura cur cv : BitVec 64}
    (hx : XAt r i cura cv n) (hc : WordAt (Vw r i n) cura 8 (cur + 16#64).toNat) : cur + 16#64 = cv :=
  BitVec.eq_of_toNat_eq (hc.2.symm.trans hx.1.2)

/-- **The parking path gives back the count and `CURRENT`**: from the parking at `n₀`, back at the way back at
`m + 1` (no stop entry and no way back on the way, before the first stop, below the horizon), the count is what it
was at the parking (the path's clone dropped, `ppos_back_cnt`) and `CURRENT` the `Thread` plus 16 (`ppos_run`). -/
theorem park_back_words {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      NoStopBefore r T (m + 1) → m < N → Back k r i (m + 1) →
      ∃ x, WordAt (Vw r i n₀) cur 8 x ∧ WordAt (Vw r i (m + 1)) cur 8 x ∧
        WordAt (Vw r i (m + 1)) f.cura 8 (cur + 16#64).toNat := by
  intro m hm hst hbk hN hmN hB
  obtain ⟨x, hx, hx63, h0, hc0, hb0⟩ := park_start H ht₀ hr₀ htb hpark hw fun x hx ↦ hN x (by omega)
  exact ⟨x, by simpa [Cnt] using hc0, ppos_back_words H hx hx63 h0 hb0 m hm hbk hst hN hmN hB⟩

/-- **The parking path gives back** (`ParkBackAt`), under `ParkHyp` with `F` the generation: PoolJoins' `ParkBack`
for one parking. -/
theorem park_back_r13 {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {n₀ T N : Nat} (H : ParkHyp Call k r i f rt cur wp tb off (InRange f.p 8) n₀ T N)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') →
      NoStopBefore r T (m + 1) → m < N → ParkBackAt k r f i n₀ t₀ m :=
  park_back H (fun _ h ↦ h) ht₀ hr₀ htb hpark hw

/-- **`WorkerHyp.off` from a parking** (`OffFrom`'s second case): under `ParkHyp` with `F` holding the pool's two
words and the generation, the parking at `n₀` of the loop with RSP `f.sp` and pool `f.p`, up to every `m` with no way
back and no stop entry, the worker's steps keep the two words, and back at `m + 1` it runs with the loop's RSP, the
pool in R14 and `WRegs`, at 66 with the word at `sp + 64` R13 (`W64`). -/
theorem worker_off_park {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
    (hWF : ∀ q, WordByte f.p q → F q) (hGF : ∀ q, InRange f.p 8 q → F q)
    {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀) (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb)
    (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀)) (hw : f.w64 = reg t₀.st.data .r13) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m < N →
      (Lift.IS r i m → Lift.QuietAt r i (WordByte f.p) m) ∧
      (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = f.sp ∧
        reg t.st.data .r14 = f.p ∧ WRegs f.sp f.cura f.q56 t.st (Vw r i (m + 1)) ∧
        (t.st.pc = Host.addrOf (k + 66) → W64 f.sp t.st (Vw r i (m + 1)))) := by
  intro m hm hbk hst hN hmN
  have hq := (park_run H ht₀ hr₀ htb hpark hw m hm hst hbk hN hmN).1
  refine ⟨fun hIS ↦ quietAt_anti hWF (hq hIS), fun hB ↦ ?_⟩
  obtain ⟨t, ht, hr, hsp, h14, hbx, hbp, hdf, h13, h16, h56, h64, -⟩ :=
    (park_back H hGF ht₀ hr₀ htb hpark hw m hm hst hbk hN hmN).2 hB
  refine ⟨t, ht, hr, hsp, h14, ⟨hbx, hbp, hdf, h16, h56⟩, fun _ ↦ ?_⟩
  unfold W64
  rw [h13]
  exact h64

/-- **The buffer of steps quiet on `F` names only `B`** (`F` outside `B`): from `n₀`, where it names only `B`, up to
every `m` before which thread `i`'s steps are quiet on `F`. -/
theorem bufIn_of_quiet {r : Run (arch lib Call Spawn)} {i : Nat} {F B : BitVec 64 → Prop} (hFB : ∀ q, ¬ F q → B q)
    {n₀ : Nat} (hb0 : BufIn r i n₀ B) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ ≤ m' → m' < m → Lift.IS r i m' → Lift.QuietAt r i F m') → BufIn r i m B := by
  intro m
  induction m with
  | zero => intro h _; rw [show n₀ = 0 by omega] at hb0; exact hb0
  | succ m ih =>
    intro hm hq
    rcases Nat.eq_or_lt_of_le hm with e | hlt
    · rw [← e]; exact hb0
    exact bufIn_next (ih (by omega) fun m' h1 h2 ↦ hq m' h1 (by omega))
      fun hIS e he ↦ ((hq m (by omega) (by omega) hIS).2 e he).imp id fun h y hy ↦ hFB _ (h y hy)

/-- **`WorkerHyp.off` from a place of the parking path** (`OffFrom`'s first case, a worker on it at the run's start):
from `PPos` at `n₀` with no history (`PPos … n₀ n₀`), not at the way back there, up to every `m` with no way back and
no stop entry, the worker's steps keep `F`, and back at `m + 1` it runs with the loop's RSP, the pool in R14 and
`WRegs`, at 66 with the word at `sp + 64` R13 (`W64`). -/
theorem worker_off_ppos {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F : BitVec 64 → Prop} {n₀ T N x : Nat} {pre : Prop}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N) (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63)
    (h0 : PPos k r i f rt cur wp tb off F x pre n₀ n₀) (hb0 : ¬ Back k r i n₀) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m < N →
      (Lift.IS r i m → Lift.QuietAt r i F m) ∧
      (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = f.sp ∧
        reg t.st.data .r14 = f.p ∧ WRegs f.sp f.cura f.q56 t.st (Vw r i (m + 1)) ∧
        (t.st.pc = Host.addrOf (k + 66) → W64 f.sp t.st (Vw r i (m + 1)))) := by
  intro m hm hbk hst hN hmN
  obtain ⟨hpos, hq, -⟩ := ppos_run H hx hx63 h0 (m + 1 - n₀) (fun m' h1 h2 ↦ ⟨hst m' h1 (by omega), fun hb ↦ by
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e; exact hb0 hb
    · exact hbk m' e (by omega) hb⟩) (fun m' h ↦ hN m' (by omega)) (by omega)
  rw [show n₀ + (m + 1 - n₀) = m + 1 by omega] at hpos
  refine ⟨fun hIS ↦ hq m hm (by omega) hIS, fun hB ↦ ?_⟩
  obtain ⟨t, ht, hr, hat, h13, -⟩ := ppos_back H hpos hB
  have key : ∀ {j}, PAt k f j (view t.st (Vw r i (m + 1))) →
      rspOf t.st.data = f.sp ∧ PK f (view t.st (Vw r i (m + 1))) :=
    fun h ↦ ⟨h.rsp, h.pk⟩
  obtain ⟨hrsp', hpk⟩ := hat.elim key key
  obtain ⟨w16, w56, w64⟩ := hpk.fw
  refine ⟨t, ht, hr, hrsp', hpk.r14, ⟨hpk.rbx, hpk.rbp, hpk.df, w16, w56⟩, fun _ ↦ ?_⟩
  unfold W64
  rw [h13]
  exact w64

/-- **What the parking path leaves buffered from a place of it** (`OffBuf`'s first case, a worker on it at the run's
start): as `park_buf`, from `PPos` at `n₀` with no history, not at the way back there. -/
theorem ppos_buf {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F B : BitVec 64 → Prop} {n₀ T N x : Nat} {pre : Prop}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N) (hx : 2 ≤ x) (hx63 : x + 2 < 2 ^ 63)
    (hFB : ∀ q, ¬ F q → B q) (h0 : PPos k r i f rt cur wp tb off F x pre n₀ n₀) (hb0 : ¬ Back k r i n₀)
    (hbuf : BufIn r i n₀ B) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' < m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' < m → ¬ StopAt r i m') →
      NoStopBefore r T m → m ≤ N → BufIn r i m B := fun m hm hbk hst hN hmN ↦
  bufIn_of_quiet hFB hbuf m hm fun m' h1 h2 ↦ (worker_off_ppos H hx hx63 h0 hb0 m' h1
    (fun m'' h3 h4 ↦ hbk m'' h3 (by omega)) (fun m'' h3 h4 ↦ hst m'' h3 (by omega))
    (fun m'' h ↦ hN m'' (by omega)) (by omega)).1

/-- **What the parking path leaves buffered** (`off_foot` for a parking, `OffBuf`'s second case): under `ParkHyp`
with `F` outside `B` (so the path's writes are all of `B`), its buffer naming only `B` at the parking's entry `n₀`,
the worker's buffer names only `B` at every `m` before which it met no stop entry and no way back. -/
theorem park_buf {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {f : PF} {rt : Runtime}
    {cur wp tb off : BitVec 64} {F B : BitVec 64 → Prop} {n₀ T N : Nat}
    (H : ParkHyp Call k r i f rt cur wp tb off F n₀ T N)
    (hFB : ∀ q, ¬ F q → B q) {t₀ : Thr MachineState} (ht₀ : (r.s n₀).thr i = some t₀)
    (hr₀ : t₀.mode = .run) (htb : t₀.tb = tb) (hpark : ParkAt k f.sp f.p f.cura f.q56 t₀.st (Vw r i n₀))
    (hw : f.w64 = reg t₀.st.data .r13) (hb0 : BufIn r i n₀ B) :
    ∀ m, n₀ ≤ m → (∀ m', n₀ < m' → m' < m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' < m → ¬ StopAt r i m') →
      NoStopBefore r T m → m ≤ N → BufIn r i m B := fun m hm hbk hst hN hmN ↦
  bufIn_of_quiet hFB hb0 m hm fun m' h1 h2 ↦ (park_run H ht₀ hr₀ htb hpark hw m' h1
    (fun m'' h3 h4 ↦ hst m'' h3 (by omega)) (fun m'' h3 h4 ↦ hbk m'' h3 (by omega))
    (fun m'' h ↦ hN m'' (by omega)) (by omega)).1

/-! ## The worker's start, from its end at the first generation load (51) back to the loop -/

section StartTail
variable {k : Nat} {sp p : BitVec 64}

/-- **A walk of the loop's frame from a place that is no cut of the parking path**, each step from such a place. -/
theorem wwalkPc (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64) {i : Nat}
    {lv : List Sym.Leaf}
    (hw : Sym.run Closure0Closure1Closure12.code Closure0Closure1Closure12.jumpTargets pCuts i tW = some lv)
    (hi : i ∉ pCuts) {u : MachineState} (hu : WAt k sp p i u) {ret : BitVec 64}
    (hret : Sym.AllOf (fun lf ↦ lf.stop.RetOk (envW sp u.data ret) k) lv) {Q : MachineState → Prop}
    (cont : Sym.AllOf (fun lf ↦ ∀ st, lf.Holds (envW sp u.data ret) k st → Eventually (PAcc k sp) Q st) lv) :
    Eventually (PAcc k sp) Q u :=
  Start.walk_thenPc hp hi hw (envW_wf hu.mapped hnw ret).toWFRo hret envW_in (fun r b n h _ ↦ envW_in r b n h) hu.pc
    (envW_match hu.rsp ret) cont

/-- **After the start's generation load** (52): to the spin's head (55) or the entry word's load (195), `WRegs`
kept. -/
theorem prun52 (hp : Placed Closure0Closure1Closure12.code k) (hnw : (wframe sp).toNat + 80 ≤ 2 ^ 64)
    {cura q56 : BitVec 64} {u : MachineState} (hu : WAt k sp p 52 u) (hr : WRegs sp cura q56 u u.data.dmem) :
    Eventually (PAcc k sp)
      (fun st ↦ (WAt k sp p 55 st ∨ WAt k sp p 195 st) ∧ WRegs sp cura q56 st st.data.dmem) u :=
  wwalkPc (ret := 0) hp hnw w52 (by decide) hu ⟨trivial, trivial, trivial⟩
    ⟨fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨.inr (leaf_wat hnw hu hs rfl rfl hq),
        leaf_wregs hnw hu.mapped hr hs (by decide +kernel)⟩,
      fun _ ⟨hs, _, hq⟩ ↦ .done _ ⟨.inl (leaf_wat hnw hu hs rfl rfl hq),
        leaf_wregs hnw hu.mapped hr hs (by decide +kernel)⟩, trivial⟩

/-- **The start's generation load** (51), from the worker's state on its view: a step within equality to 52, RBX,
RBP and DF kept. -/
theorem load51_at (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) (hnw : NoWrap p poolBytes) {tb : BitVec 64}
    {F : BitVec 64 → Prop} {Lg : G → Prop} {st : MachineState} {d : DataMem} (hw : WReg k sp p 51 st)
    (hmG : Mapped d (p + BitVec.ofNat 64 0) 8) :
    Lift.StepAt lib Call Spawn tb F (fun d₁ d₂ ↦ d₂ = d₁) Lg (view st d)
      (fun st' ↦ WReg k sp p 52 st' ∧ st'.data.dmem = d ∧ reg st'.data .rbx = reg st.data .rbx ∧
        reg st'.data .rbp = reg st.data .rbp ∧ st'.data.df = st.data.df) := by
  have hpc : view st d = ⟨(view st d).data, Host.addrOf (k + 51)⟩ := by
    show (⟨_, st.pc⟩ : MachineState) = _; rw [hw.1]; rfl
  have hb : reg (view st d).data .r14 = p := hw.2.2
  have h1 := word_load (g := .r12) hp (by decide) (by decide) ok51 rfl rfl
    (fun r hr ↦ by cases r <;> first | rfl | exact absurd rfl hr) hb hnw hmG
  have h2 := word_nowr hp (by decide) (by decide) ok51R hb hnw hmG
  have h3 := Kraken.Effects.AllAcc.mono (fun _ h ↦ h) (fun _ h ↦ h.2) (DrainWalk.allAcc_and h1 h2)
  rw [← hpc] at h3
  refine stepAt_eq (Wr := fun _ ↦ False) (wl := []) (fun _ h ↦ h.elim) (fun _ _ h ↦ h)
    (fun hl ↦ nolib_of_oneStep hp hlib ok51 (hw.1 ▸ hl)) (Kraken.Effects.AllAcc.post ?_ h3)
  rintro st' ⟨⟨h1, hm, hdf, -, hr⟩, -⟩
  exact ⟨⟨h1, (hr .rsp (by decide)).trans hw.2.1, (hr .r14 (by decide)).trans hw.2.2⟩, hm, hr .rbx (by decide),
    hr .rbp (by decide), hdf⟩

/-- **Where the worker stands after its start's end at 51**: at 51, on the way back to the loop, or back at 55 or
195 with the loop's RSP and the pool in R14; everywhere with the loop's fixed registers and frame words (`WRegs`). -/
inductive SPos (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (sp p cura q56 : BitVec 64) (F : BitVec 64 → Prop)
    (m : Nat) : Prop
  | l51 (t : Thr MachineState) : (r.s m).thr i = some t → t.mode = .run → WReg k sp p 51 t.st →
      WRegs sp cura q56 t.st (Vw r i m) → SPos k r i sp p cura q56 F m
  | seg (t : Thr MachineState) (s : MachineState) (mid : MachineState → Prop) :
      (r.s m).thr i = some t → t.mode = .run → Lift.At (RW sp) t (Vw r i m) s →
      PStep lib Call Spawn k t.tb F sp (fun _ ↦ True) s mid →
      (∀ s', mid s' → Eventually (PStep lib Call Spawn k t.tb F sp (fun _ ↦ True))
        (fun st ↦ (WAt k sp p 55 st ∨ WAt k sp p 195 st) ∧ WRegs sp cura q56 st st.data.dmem) s') →
      SPos k r i sp p cura q56 F m
  | back (t : Thr MachineState) : (r.s m).thr i = some t → t.mode = .run →
      (WReg k sp p 55 t.st ∨ WReg k sp p 195 t.st) → WRegs sp cura q56 t.st (Vw r i m) → SPos k r i sp p cura q56 F m

variable {r : Run (arch lib Call Spawn)} {i : Nat} {cura q56 : BitVec 64} {T Nf : Nat}
  (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
  (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
  (hnw : NoWrap p poolBytes) (hnf : (wframe sp).toNat + 80 ≤ 2 ^ 64) {F : BitVec 64 → Prop}
  (hFf : ∀ q, F q → ¬ InRange (wframe sp) 80 q)
  (hframe : ∀ m, NoStopBefore r T (m + 1) → m < Nf → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
  (hmapF : ∀ m, m ≤ Nf → Mapped (Vw r i m) (wframe sp) 80)
  (hmapG : ∀ m, m ≤ Nf → Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8)
include hp hlib hsys hsp hnw hnf hFf hframe hmapF hmapG

omit hp hlib hsys hsp hnw hnf hFf hframe hmapF hmapG in
theorem sready {m : Nat} {t : Thr MachineState} {u : MachineState} (ht : (r.s m).thr i = some t) (hr : t.mode = .run)
    (hat : Lift.At (RW sp) t (Vw r i m) u)
    (he : Eventually (PStep lib Call Spawn k t.tb F sp (fun _ ↦ True))
      (fun st ↦ (WAt k sp p 55 st ∨ WAt k sp p 195 st) ∧ WRegs sp cura q56 st st.data.dmem) u) :
    SPos k r i sp p cura q56 F m := by
  cases he with
  | step _ mid hs hrest => exact .seg t u mid ht hr hat hs hrest
  | done _ hq =>
    exact .back t ht hr (hq.1.elim (fun h ↦ .inl (wreg_of_wat hat h)) fun h ↦ .inr (wreg_of_wat hat h))
      (wregs_of_at hat hq.2)

omit hframe in
/-- **A step of the worker after its start's end**, not back yet, up to the frame's horizon (`m ≤ Nf`): quiet on
`F`, and below the horizon it stands somewhere after it, given that no move but its own changes its loop frame at `m`
(`hfm`; used only when the move is another's). -/
theorem spos_step {m : Nat} (hmN : m ≤ Nf) (hfm : ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
    (hbk : ¬ Back k r i m) (h : SPos k r i sp p cura q56 F m) :
    (Lift.IS r i m → Lift.QuietAt r i F m) ∧ (m < Nf → SPos k r i sp p cura q56 F (m + 1)) := by
  cases h with
  | l51 t ht hr hw hR =>
    by_cases hIS : Lift.IS r i m
    · have hs := load51_at (Call := Call) (Spawn := Spawn) (Lg := fun _ ↦ True) (tb := t.tb) (F := F) (d := Vw r i m)
        hp hlib hnw hw (hmapG m hmN)
      obtain ⟨hq, l, m₁, hl, ⟨hw', hm, hbx, hbp, hdf⟩, hat, -⟩ := stepAt_runL (s := view t.st (Vw r i m))
        (R := fun d₁ d₂ ↦ d₂ = d₁) hsys hsp ht hr ⟨rfl, rfl⟩ hs hIS trivial trivial
      have hR1 : WRegs sp cura q56 ⟨m₁, l.pc⟩ m₁.dmem :=
        ⟨hbx.trans hR.1, hbp.trans hR.2.1, hdf.trans hR.2.2.1, by rw [hm]; exact hR.2.2.2.1,
          by rw [hm]; exact hR.2.2.2.2⟩
      refine ⟨fun _ ↦ hq, fun hmN' ↦ sready hl hr ⟨hat.1, fun q _ ↦ (congrArg (fun d ↦ d.get? q) hat.2).symm⟩
        (wsegL hlib hp hFf (prun52 hp hnf ⟨hw'.1, hw'.2.1, hw'.2.2, ?_⟩ hR1))⟩
      show Mapped m₁.dmem (wframe sp) 80
      rw [← hat.2]; exact hmapF (m + 1) hmN'
    · exact ⟨fun h ↦ absurd h hIS, fun _ ↦ .l51 t ((Lift.not_step_keeps r hIS).2 t ht hr) hr hw
        (wregs_move (hfm hIS) rfl rfl rfl hR)⟩
  | seg t s mid ht hr hat hs hrest =>
    by_cases hIS : Lift.IS r i m
    · obtain ⟨hq, l, m₁, hl, hmid, hat', -⟩ := stepAt_runL hsys hsp ht hr hat hs.1 hIS trivial trivial
      exact ⟨fun _ ↦ hq, fun _ ↦ sready hl hr hat' (hrest _ hmid)⟩
    · exact ⟨fun h ↦ absurd h hIS, fun _ ↦ .seg t s mid ((Lift.not_step_keeps r hIS).2 t ht hr) hr
        (Lift.At.move (R := RW sp) (fun _ _ _ h₁ h₂ ↦ rw_trans h₁ h₂) hat (hfm hIS)) hs hrest⟩
  | back t ht _ hw _ =>
    exact absurd ⟨t, ht, hw.elim (fun h ↦ .inl h.1) fun h ↦ .inr (.inr h.1)⟩ hbk

omit hlib hsys hsp hnw hnf hFf hframe hmapF hmapG in
/-- **Back at the way back** after the start's end: only as `SPos.back`, at 55 or 195 with the loop's RSP, the pool
and `WRegs`. -/
theorem spos_back {m : Nat} (h : SPos k r i sp p cura q56 F m) (hB : Back k r i m) :
    ∃ t, (r.s m).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = sp ∧ reg t.st.data .r14 = p ∧
      WRegs sp cura q56 t.st (Vw r i m) ∧
      (t.st.pc = Host.addrOf (k + 55) ∨ t.st.pc = Host.addrOf (k + 195)) := by
  obtain ⟨t', ht', hbp⟩ := hB
  have hbp : BackPc k t'.st.pc := hbp
  cases h with
  | l51 t ht hr hw _ =>
    rw [ht] at ht'; cases ht'
    rw [hw.1] at hbp
    exact absurd hbp (not_back_of_size hp (size_of_instr hp (by decide +kernel)) (by decide))
  | seg t s mid ht hr hat hs _ =>
    rw [ht] at ht'; cases ht'
    exact absurd ((at_regs hat).1 ▸ hbp) (not_back_nb hp hs.2)
  | back t ht hr hw hR =>
    rw [ht] at ht'; cases ht'
    exact hw.elim (fun h ↦ ⟨t', ht, hr, h.2.1, h.2.2, hR, .inl h.1⟩)
      fun h ↦ ⟨t', ht, hr, h.2.1, h.2.2, hR, .inr h.1⟩

/-- **Along the way back from the start's end at `n₁`** (at 51): up to every `m` with no way back in `[n₁, m]`, before
the first stop entry of a worker and up to the frame's horizon, its steps keep `F` and it stands somewhere at `m + 1`. -/
theorem spos_run {n₁ : Nat} (h0 : SPos k r i sp p cura q56 F n₁) : ∀ d, NoStopBefore r T (n₁ + d) → n₁ + d ≤ Nf →
    (∀ m', n₁ ≤ m' → m' < n₁ + d → ¬ Back k r i m') →
    SPos k r i sp p cura q56 F (n₁ + d) ∧ ∀ m', n₁ ≤ m' → m' < n₁ + d → Lift.IS r i m' → Lift.QuietAt r i F m' := by
  intro d
  induction d with
  | zero => exact fun _ _ _ ↦ ⟨h0, fun m' h1 h2 ↦ absurd h2 (by omega)⟩
  | succ d ih =>
    intro hN hd hno
    obtain ⟨hp', hq⟩ := ih (fun x hx ↦ hN x (by omega)) (by omega) fun m' h1 h2 ↦ hno m' h1 (by omega)
    obtain ⟨hq', hp''⟩ := spos_step hp hlib hsys hsp hnw hnf hFf hmapF hmapG (by omega)
      (hframe (n₁ + d) (fun x hx ↦ hN x (by omega)) (by omega)) (hno (n₁ + d) (by omega) (by omega)) hp'
    refine ⟨hp'' (by omega), fun m' h1 h2 ↦ ?_⟩
    rcases Nat.lt_or_ge m' (n₁ + d) with h | h
    · exact hq m' h1 h
    · rw [show m' = n₁ + d by omega]; exact hq'

end StartTail

/-! ## `WorkerHyp.off` from the worker's start -/

/-- **A function with a label is placed once**: its label at `j` is the first of its name in the program, at
`k + j` for every placement `k`. -/
theorem placed_eq_of_label {F : List Directive} {j : Nat}
    (hj : (F[j]?.any fun | .label _ => true | _ => false) = true) {k k' : Nat}
    (hp : Placed F k) (hp' : Placed F k') : k' = k := by
  cases hd : F[j]? with
  | none => simp [hd] at hj
  | some d =>
    obtain ⟨hjl, hjF⟩ := List.getElem?_eq_some_iff.mp hd
    have h := hp.2 j hjl
    have h' := hp'.2 j hjl
    rw [hjF] at h h'
    cases d with
    | label l =>
      simp only [labelFirst] at h h'
      rw [h] at h'
      have := Option.some.inj h'
      omega
    | _ => simp [hd] at hj

/-- **The loop is placed once** (its code opens with its function's label). -/
theorem loop_placed_eq {k k' : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hp' : Placed Closure0Closure1Closure12.code k') : k' = k :=
  placed_eq_of_label (j := 0) (by decide +kernel) hp hp'

/-- Thread `i` stands at `n` at an end of its start (`StartEnd`), running. -/
def StartEndAt (r : Run (arch lib Call Spawn)) (i : Nat) (sp0 tb p wp t : BitVec 64) (x0 num n : Nat) : Prop :=
  ∃ t', (r.s n).thr i = some t' ∧ t'.mode = .run ∧ Start.StartEnd lib sp0 tb p wp t x0 num (view t'.st (Vw r i n))

/-- **A worker at its start's end at `n`** (`StartEnd`: at 51 ready, at a stop entry, or refused) has `StartOff` from
`n` if it takes no step before `n`: its start has ended there. -/
theorem startOff_end {r : Run (arch lib Call Spawn)} {F : BitVec 64 → Prop} {p : BitVec 64} {i : Nat}
    {sp0 tb wp t : BitVec 64} {x0 num n : Nat}
    (hpre : ∀ m < n, ¬ Lift.IS r i m ∧ ∀ t', (r.s m).thr i = some t' → t'.mode = .run)
    (h : StartEndAt r i sp0 tb p wp t x0 num n) : StartOff r F p i sp0 tb wp t x0 num n :=
  ⟨hpre, fun _ hM ↦ .inr ⟨n, Nat.le_refl _, hM, fun _ h1 h2 ↦ absurd h2 (by omega),
    fun _ h1 h2 ↦ absurd h2 (by omega), h⟩⟩

/-- **`StartOff` at the run's start from the start's statement** (`StartSafe`'s conclusion from `0`, for every `M`):
nothing comes before moment 0. -/
theorem startOff_zero {r : Run (arch lib Call Spawn)} {F : BitVec 64 → Prop} {p : BitVec 64} {i : Nat}
    {sp0 tb wp t : BitVec 64} {x0 num : Nat} (h : ∀ M, Start.StartSafeAt r i 0 F sp0 tb p wp t x0 num M) :
    StartOff r F p i sp0 tb wp t x0 num 0 :=
  ⟨fun m hm ↦ absurd hm (Nat.not_lt_zero m), fun M _ ↦ h M⟩

/-- **`StartOff` at the run's start from the start's statement `StartSafe`**, for a worker in its start at moment 0
(`StartMid` on its view, the others holding `o 0 ≤ x0` of its handle's references): `StartSafe` for every `M ≤ N`, given
the others' rely up to every `M` (`KeepOn … 0 0 M`, `CountOn … 0 M`), with no stop before `N` (`hstop`; `StartSafe`
speaks only before the first stop, `Start.startSafeAt_upto`). -/
theorem startOff_of_safe {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop} (hS : Start.StartSafe lib Call Spawn rt L S0 Lg R F)
    (hTA : ThreadsAt lib Call Spawn L S0) (hLM : LibModel rt Call lib L.errnoOff) (hOA : OwnApart Call (ThreadsOwn L))
    (hSO : SpawnOk Call Spawn rt L) {r : Run (arch lib Call Spawn)} (hr0 : r.s 0 = S0) (hlg : ∀ k, Lg (r.s k).lib)
    {i : Nat} {t0 : Thr MachineState} {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat}
    (hH : Start.StartHyp Call Lg R tp (Start.StartKept L i box tp dp p wp np nl num) (Start.StartWr L i box tp wp num))
    (hF : ∀ q, Start.StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0) (ht0 : (r.s 0).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : Start.StartStackIn L i rt sp) (hfit : Start.StartTlsFit)
    (hap : Start.StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : Start.StartCountApart L i box tp dp p wp np nl num) (hba : Start.StartBoxApart box dp p np nl)
    (hwa : Start.StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : Start.StartMid rt sp t0.tb box tp dp p wp np num nl (o 0) (view t0.st (Vw r i 0)) (Vw r i 0))
    (ho : o 0 ≤ x0) (hkeep : ∀ M, Lift.KeepOn r i F R 0 0 M) (hcount : ∀ M, Start.CountOn r i F tp o 0 M)
    (hbox : ∀ M, Start.BoxOn r i F sp box 0 M) (hboxL : ∀ M, Start.BoxNotLib r i sp box 0 M) {N : Nat}
    (hstop : ∀ j, j < N → NoStop (EndStop lib) (r.s j)) :
    StartOffTo r F p i sp t0.tb wp tp x0 num 0 N :=
  ⟨fun m hm ↦ absurd hm (Nat.not_lt_zero m), fun M _ hMN ↦ Start.startSafeAt_upto (fun M' _ hs he ↦
    hS hTA hLM hOA hSO r hr0 i M' t0 sp box tp dp p wp np x0 num nl o (fun k _ ↦ hlg k) hH hF hx0 hal ht0 hrun hstk
      hfit hap hca hba hwa hmid hs he (hkeep M') ho (hcount M') (hbox M') (hboxL M')) hstop M hMN⟩

/-- **`StartOff` at the run's start for a worker at its start's end** (at 51, at a named abort, or refused). -/
theorem startOff_end0 {r : Run (arch lib Call Spawn)} {F : BitVec 64 → Prop} {p : BitVec 64} {i : Nat}
    {sp0 tb wp t : BitVec 64} {x0 num : Nat} (h : StartEndAt r i sp0 tb p wp t x0 num 0) :
    StartOff r F p i sp0 tb wp t x0 num 0 :=
  startOff_end (fun m hm ↦ absurd hm (Nat.not_lt_zero m)) h

/-- **Before its start's first end the worker is at no place of the way back.** -/
def StartPcOff (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (sp0 tb p wp t : BitVec 64) (x0 num n_s : Nat) :
    Prop :=
  ∀ M, (∀ n', n_s ≤ n' → n' ≤ M → ¬ StartEndAt r i sp0 tb p wp t x0 num n') → ¬ Back k r i M

/-- **After a refused start** (`Spawn.StartRefused`: a thread-local key could not be made or set) the worker's steps
keep the pool's two words and it is never at the way back (OPEN, named: std's `key::unix::fail` path, not walked),
up to the horizon `N`: a refused start is an end of the process (`EndStop`), after which nothing is said. -/
def RefusedOff (k : Nat) (r : Run (arch lib Call Spawn)) (i : Nat) (F : BitVec 64 → Prop) (N : Nat) : Prop :=
  ∀ n' t', (r.s n').thr i = some t' → ProverAsm.Runtime.Spawn.StartRefused (view t'.st (Vw r i n')) → ∀ m, n' ≤ m →
    m ≤ N → (Lift.IS r i m → Lift.QuietAt r i F m) ∧ ¬ Back k r i m

/-- `RefusedOff` up to `N` holds up to any earlier horizon. -/
theorem RefusedOff.mono {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {N M : Nat}
    (h : RefusedOff k r i F N) (hMN : M ≤ N) : RefusedOff k r i F M :=
  fun n' t' ht hr m hm hmM ↦ h n' t' ht hr m hm (Nat.le_trans hmM hMN)

/-- A refused start reads the place and RSI only. -/
theorem noMem_startRefused : DrainWalk.NoMem ProverAsm.Runtime.Spawn.StartRefused := fun _ _ h ↦ h

/-- **A worker's start that does not reach its loop is an end of the dispatch** (CLAIMS-ENDS part 4, item 4): on the
thread's own state, whose memory field means nothing, the start ended at the loop's 51, or at a named abort
(`handle_alloc_error`, `AbortStop`), or refused (`Spawn.StartRefused`: std about to report a thread-local key that
could not be made or set and abort). Both sets read the place and registers only (`DrainWalk.NoMem`), so they are the
thread's, not its view's. Or the C library ended the process (`FatalStop lib`, `__cxa_thread_atexit_impl` without
memory): that one reads the return slot, so it is stated on the thread's view, where the library's call wrote it.
After a refused start the worker keeps off the pool (`RefusedOff`). -/
theorem startEnd_ends {r : Run (arch lib Call Spawn)} {i : Nat} {sp0 tb p wp t : BitVec 64} {x0 num n : Nat}
    (h : StartEndAt r i sp0 tb p wp t x0 num n) :
    ∃ t', (r.s n).thr i = some t' ∧ t'.mode = .run ∧
      ((∃ k, Placed Closure0Closure1Closure12.code k ∧ t'.st.pc = Host.addrOf (k + 51)) ∨ AbortStop t'.st ∨
        ProverAsm.Runtime.Spawn.StartRefused t'.st ∨ FatalStop lib (view t'.st (Vw r i n))) := by
  obtain ⟨t', ht', hr, hend⟩ := h
  refine ⟨t', ht', hr, ?_⟩
  cases hend with
  | refused hrf => exact .inr (.inr (.inl hrf))
  | fatal hf => exact .inr (.inr (.inr hf))
  | alloc hal => exact .inr (.inl (.inl ⟨handleAllocErrorLabel, by simp [abortEntries, handleAllocErrorLabel], hal⟩))
  | ready code at_ => exact .inl ⟨_, code, at_⟩

omit [Host] in
/-- **The start's functions other than the loop are apart from it** (neither text has the other's entry label). -/
theorem startCodes_apart : ∀ c ∈ Start.startCodes, NativeRustcX64.apart Closure0Closure1Closure12.code c = true := by
  heavy_decide

/-- **A place of the start is no place of the way back**: a place of the library, a directive of a start function
apart from the loop, or the loop's head (`HeadPath`). -/
theorem not_back_place {k : Nat} (hp : Placed Closure0Closure1Closure12.code k)
    (hlib : LibOffProg lib) {pc : Int64} (h : Start.StartPlace lib pc) :
    ¬ BackPc k pc := by
  rcases h with hl | ⟨c, hc, k', j, hc', hj, rfl⟩ | ⟨k', j, hk', hj, rfl⟩
  · exact not_back_lib hp hlib hl
  · exact not_back_apart hp hc' (startCodes_apart c hc) hj
  · rw [loop_placed_eq hp hk']
    exact not_back_head hp hj

/-- **At an end of its start the worker is not at the way back**: at 51, at a stop entry, or refused
(`RefusedOff`). -/
theorem not_back_end {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop}
    (hp : Placed Closure0Closure1Closure12.code k) (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels)
    {N : Nat} (href : RefusedOff k r i F N) {sp0 tb p wp t : BitVec 64} {x0 num n : Nat}
    (h : StartEndAt r i sp0 tb p wp t x0 num n) (hnN : n ≤ N) : ¬ Back k r i n := by
  obtain ⟨t', ht', -, hend⟩ := h
  rintro ⟨t'', ht'', hbp⟩
  rw [ht'] at ht''; cases ht''
  have hbp : BackPc k t'.st.pc := hbp
  cases hend with
  | refused hrf => exact (href n t' ht' hrf n (Nat.le_refl _) hnN).2 ⟨t', ht', hbp⟩
  | alloc hal =>
    exact not_back_stop hp hst0 (st := view t'.st (Vw r i n))
      ⟨_, by simp [stopEntries, handleAllocErrorLabel], hal⟩ hbp
  | fatal hf =>
    exact not_back_stop hp hst0 (st := view t'.st (Vw r i n)) ⟨_, by simp [stopEntries], hf.1⟩ hbp
  | ready code at_ =>
    have at_ : t'.st.pc = Host.addrOf (k + 51) := by rw [loop_placed_eq hp code] at at_; exact at_
    rw [at_] at hbp
    exact not_back_of_size hp (size_of_instr hp (by decide +kernel)) (by decide) hbp

/-- **`StartPcOff` from the start's statement**: before `n_s` the worker is as at `n_s` (it takes no step and runs);
from `n_s` on, before its start's first end, it stands at a place of the start (`StartPlace`), and at `n_s` itself it
may stand at an end. -/
theorem startPcOff_to {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {p : BitVec 64}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) {sp0 tb wp t : BitVec 64} {x0 num n_s N : Nat}
    (hso : StartOffTo r F p i sp0 tb wp t x0 num n_s N) (hN : n_s ≤ N) (href : RefusedOff k r i F N) :
    ∀ M, M ≤ N → (∀ n', n_s ≤ n' → n' ≤ M → ¬ StartEndAt r i sp0 tb p wp t x0 num n') → ¬ Back k r i M := by
  intro M hMN hno hB
  rcases Nat.lt_or_ge M n_s with hlt | hge
  · -- before the start: the same thread at `n_s`
    obtain ⟨t₁, ht₁, hb₁⟩ := hB
    have hrun := (hso.1 M hlt).2 t₁ ht₁
    have hkeep : ∀ d, M + d ≤ n_s → (r.s (M + d)).thr i = some t₁ := by
      intro d
      induction d with
      | zero => exact fun _ ↦ ht₁
      | succ d ih =>
        intro h
        exact (Lift.not_step_keeps r (hso.1 (M + d) (by omega)).1).2 t₁ (ih (by omega)) hrun
    have htn : (r.s n_s).thr i = some t₁ := by
      have := hkeep (n_s - M) (by omega)
      rwa [show M + (n_s - M) = n_s by omega] at this
    rcases hso.2 n_s (Nat.le_refl _) hN with ⟨-, t', ht', hpl⟩ | ⟨n', h1, h2, -, -, t', ht', hr', hend⟩
    · rw [htn] at ht'; cases ht'
      exact not_back_place hp hlib hpl hb₁
    · have e : n' = n_s := by omega
      subst e
      exact not_back_end hp hst0 href ⟨t', ht', hr', hend⟩ hN ⟨t₁, htn, hb₁⟩
  · rcases hso.2 M hge hMN with ⟨-, t', ht', hpl⟩ | ⟨n', h1, h2, -, -, t', ht', hr', hend⟩
    · obtain ⟨t₁, ht₁, hb₁⟩ := hB
      rw [ht'] at ht₁; cases ht₁
      exact not_back_place hp hlib hpl hb₁
    · exact hno n' h1 h2 ⟨t', ht', hr', hend⟩

theorem startPcOff_of {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {F : BitVec 64 → Prop} {p : BitVec 64}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels) {sp0 tb wp t : BitVec 64} {x0 num n_s : Nat}
    (hso : StartOff r F p i sp0 tb wp t x0 num n_s) (href : ∀ N, RefusedOff k r i F N) :
    StartPcOff k r i sp0 tb p wp t x0 num n_s := fun M ↦
  startPcOff_to hp hlib hst0 (hso.to (max M n_s)) (Nat.le_max_right _ _) (href _) M (Nat.le_max_left _ _)

/-- **`WorkerHyp.off` from the worker's start, up to `N`** (`OffFrom`'s first case, `n₀ = 0`): by
`StartOffTo … N`, its loop RSP `sp0 − 376` = `sp`; the start's end at the generation load (51) goes back to 55 or 195
(`SPos`) with `WRegs` (the
ready end's, with `cura` `CURRENT`'s address and `q56` three times the worker's number), an allocation's failure is a
stop entry, a refused start is `RefusedOff`; before its first end it is not at the way back (`startPcOff_of`). The
loop is placed once (`loop_placed_eq`), and no label is at a stop entry (`LabelsAlone`). The loop frame is the
worker's own (`hframe`) only before the first stop entry of a worker of the `T` threads and below the frame's horizon
`Nf` (the joint induction knows the others' footprints only below the move it is at): the step at `m` is quiet given
the frame below `m`, and where it stands after it needs the frame at `m`. -/
theorem worker_off_start_to {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {sp p cura q56 : BitVec 64}
    {T Nf : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hnw : NoWrap p poolBytes) (hnf : (wframe sp).toNat + 80 ≤ 2 ^ 64) {F : BitVec 64 → Prop}
    (hFf : ∀ q, F q → ¬ InRange (wframe sp) 80 q)
    (hframe : ∀ m, NoStopBefore r T (m + 1) → m < Nf → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
    (hmapF : ∀ m, m ≤ Nf → Mapped (Vw r i m) (wframe sp) 80)
    (hmapG : ∀ m, m ≤ Nf → Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels)
    {sp0 tb wp t : BitVec 64} {x0 num n_s N : Nat} (hso : StartOffTo r F p i sp0 tb wp t x0 num n_s N)
    (hN : n_s ≤ N) (hsp0 : sp0 - 376#64 = sp) (href : RefusedOff k r i F N)
    (hcura : cura = Start.blockOf tb (addrOf currentDtpoffLabel)) (hq56 : q56.toNat = 3 * num) :
    ∀ m, m + 1 ≤ N → (∀ m', 0 < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T m → m ≤ Nf →
      (Lift.IS r i m → Lift.QuietAt r i F m) ∧
      (NoStopBefore r T (m + 1) → m < Nf →
        Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = sp ∧
        reg t.st.data .r14 = p ∧ WRegs sp cura q56 t.st (Vw r i (m + 1)) ∧
        (t.st.pc = Host.addrOf (k + 66) → W64 sp t.st (Vw r i (m + 1)))) := by
  classical
  intro m hmN hbk hst hNm hmNf
  -- before `n_s` the worker takes no step
  have hpre : ∀ m', m' < n_s → ¬ Lift.IS r i m' := fun m' h ↦ (hso.1 m' h).1
  have hpc := startPcOff_to hp hlib hst0 hso hN href
  by_cases hE : ∃ n', n_s ≤ n' ∧ n' ≤ m + 1 ∧ StartEndAt r i sp0 tb p wp t x0 num n'
  · -- the first end `n₁`, the start quiet up to it
    let n₁ := Nat.find hE
    obtain ⟨hn1, hn2, t', ht', hr', hend⟩ := Nat.find_spec hE
    have hmin : ∀ n', n_s ≤ n' → n' < n₁ → ¬ StartEndAt r i sp0 tb p wp t x0 num n' := fun n' h1 h2 h ↦
      Nat.find_min hE h2 ⟨h1, by omega, h⟩
    have hq1 : Lift.Quiet r i F n_s n₁ := by
      rcases hso.2 n₁ hn1 (by omega) with ⟨⟨hq, -⟩, -⟩ | ⟨n'', h1, h2, hq, -, t'', ht'', hr'', he''⟩
      · exact hq
      · rcases Nat.eq_or_lt_of_le h2 with e | e
        · rw [← e]; exact hq
        · exact absurd ⟨t'', ht'', hr'', he''⟩ (hmin n'' h1 e)
    have hqb : ∀ m', m' < n₁ → Lift.IS r i m' → Lift.QuietAt r i F m' := fun m' h hIS ↦
      hq1 m' (Nat.le_of_not_lt fun h' ↦ hpre m' h' hIS) h hIS
    cases hend with
    | refused hrf =>
      have hR := href n₁ t' ht' hrf
      refine ⟨fun hIS ↦ ?_, fun _ _ hB ↦ ?_⟩
      · rcases Nat.lt_or_ge m n₁ with h | h
        · exact hqb m h hIS
        · exact (hR m h (by omega)).1 hIS
      · exact absurd hB (hR (m + 1) hn2 hmN).2
    | alloc hal =>
      have hstop : AtStop (view t'.st (Vw r i n₁)) := ⟨_, by simp [stopEntries, handleAllocErrorLabel], hal⟩
      rcases Nat.lt_or_ge m n₁ with h | h
      · refine ⟨hqb m h, fun _ _ hB ↦ ?_⟩
        obtain ⟨t'', ht'', hbp⟩ := hB
        rw [show m + 1 = n₁ by omega, ht'] at ht''; cases ht''
        exact absurd hbp (not_back_stop hp hst0 hstop)
      · exact absurd ⟨t', ht', hstop⟩ (hst n₁ h)
    | fatal hf =>
      -- the C library's `abort`: a stop entry, as `alloc`'s
      have hstop : AtStop (view t'.st (Vw r i n₁)) := ⟨_, by simp [stopEntries], hf.1⟩
      rcases Nat.lt_or_ge m n₁ with h | h
      · refine ⟨hqb m h, fun _ _ hB ↦ ?_⟩
        obtain ⟨t'', ht'', hbp⟩ := hB
        rw [show m + 1 = n₁ by omega, ht'] at ht''; cases ht''
        exact absurd hbp (not_back_stop hp hst0 hstop)
      · exact absurd ⟨t', ht', hstop⟩ (hst n₁ h)
    | ready code at_ rsp pool _ _ _ _ _ _ _ _ rbx rbp df w16 w56 =>
      rw [loop_placed_eq hp code] at at_
      have hR : WRegs sp cura q56 t'.st (Vw r i n₁) :=
        ⟨rbx, rbp, df, by rw [hcura, ← hsp0]; exact w16, by
          rw [← hsp0, hq56]; rwa [Nat.mod_eq_of_lt (hq56 ▸ q56.isLt)] at w56⟩
      have h0 : SPos k r i sp p cura q56 F n₁ := .l51 t' ht' hr' ⟨at_, rsp.trans hsp0, pool⟩ hR
      have hb1 : ¬ Back k r i n₁ := fun ⟨t'', ht'', hbp⟩ ↦ by
        rw [ht'] at ht''; cases ht''
        have hbp : BackPc k (Host.addrOf (k + 51)) := at_ ▸ hbp
        exact not_back_of_size hp (size_of_instr hp (by decide +kernel)) (by decide) hbp
      rcases Nat.lt_or_ge m n₁ with h | h
      · refine ⟨hqb m h, fun _ _ hB ↦ ?_⟩
        rw [show m + 1 = n₁ by omega] at hB
        exact absurd hB hb1
      · have hbm : ∀ m', n₁ ≤ m' → m' ≤ m → ¬ Back k r i m' := fun m' h1 h2 ↦ by
          rcases Nat.eq_or_lt_of_le h1 with e | e
          · rw [← e]; exact hb1
          · exact hbk m' (by omega) h2
        -- where it stands at `m`, from the frame below `m`
        obtain ⟨hposm, -⟩ := spos_run hp hlib hsys hsp hnw hnf hFf hframe hmapF hmapG h0 (m - n₁)
          (by rw [show n₁ + (m - n₁) = m by omega]; exact hNm) (by omega) fun m' h1 h2 ↦ hbm m' h1 (by omega)
        rw [show n₁ + (m - n₁) = m by omega] at hposm
        refine ⟨fun hIS ↦ (spos_step hp hlib hsys hsp hnw hnf hFf hmapF hmapG hmNf (fun h ↦ absurd hIS h)
          (hbm m h (Nat.le_refl _)) hposm).1 hIS, fun hN1 hmN1 hB ↦ ?_⟩
        have hpos := (spos_step hp hlib hsys hsp hnw hnf hFf hmapF hmapG hmNf (hframe m hN1 hmN1)
          (hbm m h (Nat.le_refl _)) hposm).2 hmN1
        obtain ⟨t₁, ht₁, hr₁, hsp₁, h14, hR, hpc₁⟩ := spos_back hp hpos hB
        refine ⟨t₁, ht₁, hr₁, hsp₁, h14, hR, fun h66 ↦ absurd hpc₁ ?_⟩
        rw [h66]
        exact fun h ↦ h.elim (back66_ne55 hp) (back66_ne hp)
  · -- not ended by `m + 1`: still in the start
    have hnb : ¬ Back k r i (m + 1) := hpc (m + 1) hmN fun n' h1 h2 h ↦ hE ⟨n', h1, h2, h⟩
    refine ⟨fun hIS ↦ ?_, fun _ _ hB ↦ absurd hB hnb⟩
    have hm : n_s ≤ m := Nat.le_of_not_lt fun h ↦ hpre m h hIS
    rcases hso.2 (m + 1) (by omega) hmN with ⟨⟨hq, -⟩, -⟩ | ⟨n'', h1, h2, -, -, t'', ht'', hr'', he''⟩
    · exact hq m hm (by omega) hIS
    · exact absurd ⟨n'', h1, h2, t'', ht'', hr'', he''⟩ hE

/-- **The worker's start gives back the words** (`WorkerHyp.off`'s words from the start): back at the way back at
`m + 1`, the start has ended ready at 51 at some `n₁ ≤ m + 1` (a refused start is never back, an aborted one is at a
stop entry), where `CURRENT` holds the start's `Thread` `t` plus 16 (`cv`) and the count `c + 2` with `c ≤ x0`
(`StartEnd.ready`, room by `x0 + 5 < 2 ^ 63`); from there to `m + 1` the worker writes only its loop frame (`SPos` at
the bytes off the frame), the others keep the words (`hkx`, below `Nf`) and the library owns none of them. -/
theorem start_words {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {sp p cura q56 cv : BitVec 64}
    {T Nf : Nat}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hnw : NoWrap p poolBytes) (hnf : (wframe sp).toNat + 80 ≤ 2 ^ 64) {F : BitVec 64 → Prop}
    (hframe : ∀ m, NoStopBefore r T (m + 1) → m < Nf → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
    (hmapF : ∀ m, m ≤ Nf → Mapped (Vw r i m) (wframe sp) 80)
    (hmapG : ∀ m, m ≤ Nf → Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels)
    {sp0 tb wp t : BitVec 64} {x0 num n_s N : Nat} (hso : StartOffTo r F p i sp0 tb wp t x0 num n_s N)
    (hN : n_s ≤ N) (hsp0 : sp0 - 376#64 = sp) (href : RefusedOff k r i F N)
    (hcura : cura = Start.blockOf tb (addrOf currentDtpoffLabel)) (hq56 : q56.toNat = 3 * num)
    (hcv : t + 16#64 = cv) (hx0 : x0 + 5 < 2 ^ 63)
    (hxF : ∀ q, XB cura cv q → ¬ InRange (wframe sp) 80 q) (hxo : ∀ m q, XB cura cv q → ¬ Call.own (r.s m).lib q)
    (hkx : ∀ m, NoStopBefore r T (m + 1) → m < Nf → ¬ Lift.IS r i m →
      Lift.Keeps (XB cura cv) (Vw r i m) (Vw r i (m + 1))) :
    ∀ m, m + 1 ≤ N → (∀ m', 0 < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m < Nf → Back k r i (m + 1) → XAt r i cura cv (m + 1) := by
  intro m hmN hbk hst hN1 hmN1 hB
  have hpc := startPcOff_to hp hlib hst0 hso hN href
  obtain ⟨n₁, hn1, hn2, t', ht', hr', hend⟩ : ∃ n', n_s ≤ n' ∧ n' ≤ m + 1 ∧ StartEndAt r i sp0 tb p wp t x0 num n' :=
    Classical.byContradiction fun hE ↦ hpc (m + 1) hmN (fun n' h1 h2 h ↦ hE ⟨n', h1, h2, h⟩) hB
  -- an end at a stop entry: before `m + 1` it is a stop, at `m + 1` it is no way back
  have hstop : AtStop (view t'.st (Vw r i n₁)) → False := fun hs ↦ by
    rcases Nat.lt_or_ge m n₁ with h | h
    · obtain ⟨t'', ht'', hbp⟩ := hB
      rw [show m + 1 = n₁ by omega, ht'] at ht''; cases ht''
      exact not_back_stop hp hst0 hs hbp
    · exact hst n₁ h ⟨t', ht', hs⟩
  cases hend with
  | refused hrf => exact absurd hB (href n₁ t' ht' hrf (m + 1) hn2 hmN).2
  | alloc hal => exact (hstop ⟨_, by simp [stopEntries, handleAllocErrorLabel], hal⟩).elim
  | fatal hf => exact (hstop ⟨_, by simp [stopEntries], hf.1⟩).elim
  | ready code at_ rsp pool _ _ _ current _ _ count _ rbx rbp df w16 w56 =>
    rw [loop_placed_eq hp code] at at_
    obtain ⟨c, hc, hcnt⟩ := count
    have hx1 : XAt r i cura cv n₁ :=
      xat_of hcv (by rw [hcura]; exact current) hcnt (by omega) (by omega)
    have hR : WRegs sp cura q56 t'.st (Vw r i n₁) :=
      ⟨rbx, rbp, df, by rw [hcura, ← hsp0]; exact w16, by
        rw [← hsp0, hq56]; rwa [Nat.mod_eq_of_lt (hq56 ▸ q56.isLt)] at w56⟩
    -- from the start's end the worker writes only its loop frame
    have h0 : SPos k r i sp p cura q56 (fun q ↦ ¬ InRange (wframe sp) 80 q) n₁ :=
      .l51 t' ht' hr' ⟨at_, rsp.trans hsp0, pool⟩ hR
    have hb1 : ¬ Back k r i n₁ := fun ⟨t'', ht'', hbp⟩ ↦ by
      rw [ht'] at ht''; cases ht''
      have hbp : BackPc k (Host.addrOf (k + 51)) := at_ ▸ hbp
      exact not_back_of_size hp (size_of_instr hp (by decide +kernel)) (by decide) hbp
    have hbm : ∀ m', n₁ ≤ m' → m' < m + 1 → ¬ Back k r i m' := fun m' h1 h2 ↦ by
      rcases Nat.eq_or_lt_of_le h1 with e | e
      · rw [← e]; exact hb1
      · exact hbk m' (by omega) (by omega)
    obtain ⟨-, hq⟩ := spos_run hp hlib hsys hsp hnw hnf (fun _ h ↦ h) hframe hmapF hmapG h0 (m + 1 - n₁)
      (by rw [show n₁ + (m + 1 - n₁) = m + 1 by omega]; exact hN1) (by omega)
      fun m' h1 h2 ↦ hbm m' h1 (by omega)
    have hx := hx1.run (fun q h ↦ hxF q h) hxo (m + 1 - n₁) fun m' h1 h2 ↦
      ⟨hq m' h1 h2, hkx m' (fun x hx ↦ hN1 x (by omega)) (by omega)⟩
    rwa [show n₁ + (m + 1 - n₁) = m + 1 by omega] at hx

/-- **What the worker's start leaves buffered** (`off_foot` from the start, `OffBuf`'s first case): with the start
keeping `F` up to `Ns` (`StartOffTo`), `F` outside `B`, and its buffer naming only `B` at the run's start, the worker's
buffer names only `B` at every `m ≤ Ns` before which it met no stop entry and no way back. With `F` the pool's two
words and the bytes outside `B`, `StartSafe`'s premise is that the start's writes (`StartWr`) are in `B` and apart
from the two words. -/
theorem start_buf {k : Nat} {r : Run (arch lib Call Spawn)} {i : Nat} {sp p : BitVec 64}
    (hp : Placed Closure0Closure1Closure12.code k) (hlib : LibOffProg lib)
    (hsys : lib (Kraken.label! "syscall")) (hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hnw : NoWrap p poolBytes) (hnf : (wframe sp).toNat + 80 ≤ 2 ^ 64) {F B : BitVec 64 → Prop}
    (hFf : ∀ q, F q → ¬ InRange (wframe sp) 80 q) {T N : Nat}
    (hframe : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1)))
    (hmapF : ∀ m, m ≤ N → Mapped (Vw r i m) (wframe sp) 80)
    (hmapG : ∀ m, m ≤ N → Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8)
    (hst0 : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels)
    {sp0 tb wp t : BitVec 64} {x0 num n_s Ns : Nat} (hso : StartOffTo r F p i sp0 tb wp t x0 num n_s Ns)
    (hns : n_s ≤ Ns) (hsp0 : sp0 - 376#64 = sp) (href : RefusedOff k r i F Ns) {cura q56 : BitVec 64}
    (hcura : cura = Start.blockOf tb (addrOf currentDtpoffLabel)) (hq56 : q56.toNat = 3 * num)
    (hFB : ∀ q, ¬ F q → B q) (hb0 : BufIn r i 0 B) :
    ∀ m, (∀ m', 0 < m' → m' < m → ¬ Back k r i m') → (∀ m', m' < m → ¬ StopAt r i m') → NoStopBefore r T m →
      m ≤ N → m ≤ Ns → BufIn r i m B :=
  fun m hbk hst hN hmN hmNs ↦ bufIn_of_quiet hFB hb0 m (Nat.zero_le m) fun m' _ h2 ↦
    (worker_off_start_to hp hlib hsys hsp hnw hnf hFf hframe hmapF hmapG hst0 hso hns hsp0 href hcura hq56 m'
      (by omega) (fun m'' h3 h4 ↦ hbk m'' h3 (by omega)) (fun m'' h3 ↦ hst m'' (by omega))
      (fun x hx ↦ hN x (by omega)) (by omega)).1

/-! ## `WorkerHyp.off` and `OffBuf` -/

/-- **What the paths not walked need**, worker `i` of the loop at `k` with the loop's RSP `sp`, the pool `p`, its
frame words `cura` and `q56`, what those paths may leave buffered `Bo`:
- the loop and the library (`hp`, `hlib`, `hsys`, `hsp`, `stops`), the pool and the loop frame not wrapping, the frame
  its own and mapped, the generation mapped (`nwP`, `nwF`, `frame`, `mapF`, `mapG`);
- the run's start (`start`), the worker not at a walked place with its words there (`Walked0`, `XAt`): on its start,
  its statement up to `Ns ≥ N` (`StartOffTo`, `hNs`) keeping
  bytes `F`, which hold the pool's two words (`fWords`), no byte of the frame (`fFrame`) and every byte outside the
  frame and `Bo` (`fBo`), its loop RSP, `cura` `CURRENT`'s address in its block and `q56` three times its number
  (before or inside its start, or at its end: `startOff_end`); or on the parking path (`PPos … 0 0`, not at the way
  back), `ParkHyp` with bytes `Fp` holding the pool's two words and every byte outside the frame and `Bo`; a refused
  start `RefusedOff`; the buffer at the run's start naming only the frame and `Bo` (`buf0`);
- each parking (`park`), where `ParkAt` holds: the worker runs and `ParkHyp` holds with bytes `Fp` holding the pool's
  two words, the generation, and every byte outside the frame and `Bo`.
`ParkHyp` is at the `T` threads and the horizon `N`, so what it gives holds before the first stop entry of their
workers and below `N`. The start's statement is asked up to `Ns`: `N` gives where the worker stands up to `N`
(`worker_off`, `off_foot`), `N + 1` also its step at `N` (`off_quiet`); a worker in its start at moment 0 has it only
up to the move whose rely is known (`StartIn`).

The words (`XAt`, `CURRENT` holding `cv`, the `Thread` plus 16): a start's `Thread` is `cv - 16` and its `x0` leaves
room (`x0 + 5 < 2 ^ 63`: the count `c + 2` at the start's end, `c ≤ x0`, and the words' room 3, `XAt`, which a
parking path holding its clone at a window's start still leaves 2); a parking path at moment 0 is at `cv - 16`'s; a
worker at a walked place at moment 0 with the words is walked from there (`OffFrom`, `wpos_zero`); at each parking
they hold (`OffFrom`) and `park` may take them; their bytes are apart from the loop frame and the pool's two words
(`xF`), no library state's (`xown`) and kept by the others' moves before the first stop and below `N` (`kx`). -/
structure OffHyp (k : Nat) (r : Run (arch lib Call Spawn)) (p sp cura q56 cv : BitVec 64) (i : Nat)
    (Bo F : BitVec 64 → Prop) (T N Ns : Nat) : Prop where
  hp : Placed Closure0Closure1Closure12.code k
  hlib : LibOffProg lib
  hsys : lib (Kraken.label! "syscall")
  hsp : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc
  stops : LabelsAlone ProverX64V3Clmul.DispKit.stopLabels
  nwP : NoWrap p poolBytes
  nwF : (wframe sp).toNat + 80 ≤ 2 ^ 64
  frame : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m → RW sp (Vw r i m) (Vw r i (m + 1))
  mapF : ∀ m, m ≤ N → Mapped (Vw r i m) (wframe sp) 80
  mapG : ∀ m, m ≤ N → Mapped (Vw r i m) (p + BitVec.ofNat 64 0) 8
  fFrame : ∀ q, F q → ¬ InRange (wframe sp) 80 q
  fWords : ∀ q, WordByte p q → F q
  fBo : ∀ q, ¬ F q → InRange (wframe sp) 80 q ∨ Bo q
  hNs : N ≤ Ns
  start : ¬ (Walked0 k r p sp cura q56 i ∧ XAt r i cura cv 0) →
    (∃ sp0 tb wp t x0 num n_s, StartOffTo r F p i sp0 tb wp t x0 num n_s Ns ∧ n_s ≤ Ns ∧ sp0 - 376#64 = sp ∧
      cura = Start.blockOf tb (addrOf currentDtpoffLabel) ∧ q56.toNat = 3 * num ∧ t + 16#64 = cv ∧
      x0 + 5 < 2 ^ 63) ∨
    (¬ Back k r i 0 ∧ ∃ w64 rt cur wp tb off Fp x, 2 ≤ x ∧ x + 3 < 2 ^ 63 ∧
      PPos k r i ⟨sp, p, cura, q56, w64⟩ rt cur wp tb off Fp x True 0 0 ∧
      ParkHyp Call k r i ⟨sp, p, cura, q56, w64⟩ rt cur wp tb off Fp 0 T N ∧ (∀ q, WordByte p q → Fp q) ∧
      (∀ q, ¬ Fp q → InRange (wframe sp) 80 q ∨ Bo q) ∧ cur + 16#64 = cv)
  refused : RefusedOff k r i F Ns
  buf0 : BufIn r i 0 (fun q ↦ InRange (wframe sp) 80 q ∨ Bo q)
  park : ∀ n₀ t₀, n₀ ≤ N → (r.s n₀).thr i = some t₀ → ParkAt k sp p cura q56 t₀.st (Vw r i n₀) →
    XAt r i cura cv n₀ →
    t₀.mode = .run ∧
    ∃ rt cur wp off Fp, ParkHyp Call k r i ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩ rt cur wp t₀.tb off Fp n₀ T N ∧
      (∀ q, WordByte p q → Fp q) ∧ (∀ q, InRange p 8 q → Fp q) ∧ (∀ q, ¬ Fp q → InRange (wframe sp) 80 q ∨ Bo q)
  xF : ∀ q, XB cura cv q → ¬ InRange (wframe sp) 80 q ∧ ¬ WordByte p q
  xown : ∀ m q, XB cura cv q → ¬ Call.own (r.s m).lib q
  kx : ∀ m, NoStopBefore r T (m + 1) → m < N → ¬ Lift.IS r i m →
    Lift.Keeps (XB cura cv) (Vw r i m) (Vw r i (m + 1))

/-- Where a path not walked starts at a parking, `ParkAt` holds. -/
theorem offFrom_park {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 : BitVec 64}
    {i n₀ : Nat} {t₀ : Thr MachineState} (hw : WReg k sp p 69 t₀.st)
    (hR : WRegs sp cura q56 t₀.st (Vw r i n₀)) (h64 : W64 sp t₀.st (Vw r i n₀)) :
    ParkAt k sp p cura q56 t₀.st (Vw r i n₀) :=
  ⟨hw.1, hw.2.1, hw.2.2, hR.1, hR.2.1, h64, hR.2.2.2.1, hR.2.2.2.2, hR.2.2.1⟩

/-- **`WorkerHyp.off`**: from the run's start, on the worker's start (`worker_off_start_to`) or on the parking path
(`worker_off_ppos`), and from each parking (`worker_off_park`). -/
theorem worker_off {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N Ns : Nat}
    {Bo F : BitVec 64 → Prop} (H : OffHyp (Call := Call) k r p sp cura q56 cv i Bo F T N Ns) :
    ∀ n₀, OffFrom k r p sp cura q56 cv (fun _ ↦ True) i n₀ → ∀ m, n₀ ≤ m →
      (∀ m', n₀ < m' → m' ≤ m → ¬ Back k r i m') → (∀ m', n₀ ≤ m' → m' ≤ m → ¬ StopAt r i m') →
      NoStopBefore r T (m + 1) → m < N →
      (Lift.IS r i m → Lift.QuietAt r i (WordByte p) m) ∧
      (Back k r i (m + 1) → ∃ t, (r.s (m + 1)).thr i = some t ∧ t.mode = .run ∧ rspOf t.st.data = sp ∧
        reg t.st.data .r14 = p ∧ WRegs sp cura q56 t.st ((r.s (m + 1)).view (arch lib Call Spawn) i) ∧
        (t.st.pc = Host.addrOf (k + 66) → W64 sp t.st ((r.s (m + 1)).view (arch lib Call Spawn) i)) ∧
        XAt r i cura cv (m + 1)) := by
  intro n₀ hfrom m hm hbk hst hN hmN
  rcases hfrom with ⟨rfl, hW0⟩ | ⟨t₀, ht₀, hw, hR, h64, -, hX⟩
  · rcases H.start hW0 with ⟨sp0, tb, wp, t, x0, num, n_s, hso, hns, hsp0, hcura, hq56, hcv, hx0⟩ |
      ⟨hb0, w64, rt, cur, wp, tb, off, Fp, x, hx, hx63, h0, HP, hW, -, hcv⟩
    · have h := worker_off_start_to H.hp H.hlib H.hsys H.hsp H.nwP H.nwF H.fFrame H.frame H.mapF H.mapG H.stops hso
        hns hsp0 H.refused hcura hq56 m (by have := H.hNs; omega) hbk (fun m' h ↦ hst m' (Nat.zero_le _) h)
        (fun x hx ↦ hN x (by omega)) hmN.le
      refine ⟨fun hIS ↦ quietAt_anti H.fWords (h.1 hIS), fun hB ↦ ?_⟩
      obtain ⟨t', ht', hr', hsp', h14, hR', h66⟩ := h.2 hN hmN hB
      exact ⟨t', ht', hr', hsp', h14, hR', h66, start_words H.hp H.hlib H.hsys H.hsp H.nwP H.nwF H.frame H.mapF H.mapG
        H.stops hso hns hsp0 H.refused hcura hq56 hcv hx0 (fun q h ↦ (H.xF q h).1) H.xown H.kx m
        (by have := H.hNs; omega) hbk (fun m' h ↦ hst m' (Nat.zero_le _) h) hN hmN hB⟩
    · obtain ⟨hq, hB⟩ := worker_off_ppos HP hx (by omega) h0 hb0 m hm hbk hst hN hmN
      refine ⟨fun hIS ↦ quietAt_anti hW (hq hIS), fun hb ↦ ?_⟩
      obtain ⟨t', ht', hr', hsp', h14, hR', h66⟩ := hB hb
      obtain ⟨hn, hc⟩ := ppos_back_words HP hx (by omega) h0 hb0 m hm hbk hst hN hmN hb
      exact ⟨t', ht', hr', hsp', h14, hR', h66, xat_of hcv hc hn hx hx63⟩
  · have hpark := offFrom_park (r := r) hw hR h64
    obtain ⟨hr₀, rt, cur, wp, off, Fp, HP, hW, hG, -⟩ := H.park n₀ t₀ (by omega) ht₀ hpark hX
    obtain ⟨hq, hB⟩ := worker_off_park (f := ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩) HP hW hG ht₀ hr₀ rfl hpark rfl
      m hm hbk hst hN hmN
    refine ⟨hq, fun hb ↦ ?_⟩
    obtain ⟨t', ht', hr', hsp', h14, hR', h66⟩ := hB hb
    have hcv := cv_of_park hX HP.cura0
    obtain ⟨x, hx0, hx1, hc⟩ := park_back_words (f := ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩) HP ht₀ hr₀ rfl hpark
      rfl m hm hst hbk hN hmN hb
    obtain ⟨x', hx', h2, h63⟩ := hX.2
    rw [← hcv, BitVec.add_sub_cancel] at hx'
    have e : x = x' := hx0.2.symm.trans hx'.2
    subst e
    exact ⟨t', ht', hr', hsp', h14, hR', h66, xat_of hcv hc hx1 h2 h63⟩

/-- **`OffBuf`** (`off_foot`): the paths not walked leave buffered only the loop frame and `Bo`, from the run's start
(`start_buf`, `ppos_buf`) and from each parking (`park_buf`). -/
theorem off_foot {k : Nat} {r : Run (arch lib Call Spawn)} {p sp cura q56 cv : BitVec 64} {i T N Ns : Nat}
    {Bo F : BitVec 64 → Prop} (H : OffHyp (Call := Call) k r p sp cura q56 cv i Bo F T N Ns) :
    OffBuf k r p sp cura q56 cv i Bo T N := by
  intro n₀ hfrom m hm hbk hst hN hmN
  rcases hfrom with ⟨rfl, hW0⟩ | ⟨t₀, ht₀, hw, hR, h64, hb0, hX⟩
  · rcases H.start hW0 with ⟨sp0, tb, wp, t, x0, num, n_s, hso, hns, hsp0, hcura, hq56, -⟩ |
      ⟨hb0, w64, rt, cur, wp, tb, off, Fp, x, hx, hx63, h0, HP, -, hB, -⟩
    · exact start_buf H.hp H.hlib H.hsys H.hsp H.nwP H.nwF H.fFrame H.frame H.mapF H.mapG H.stops hso hns hsp0
        H.refused hcura hq56 H.fBo H.buf0 m hbk (fun m' h ↦ hst m' (Nat.zero_le _) h) hN hmN
        (by have := H.hNs; omega)
    · exact ppos_buf HP hx (by omega) hB h0 hb0 H.buf0 m (Nat.zero_le _) hbk hst hN hmN
  · have hpark := offFrom_park (r := r) hw hR h64
    obtain ⟨hr₀, rt, cur, wp, off, Fp, HP, -, -, hB⟩ := H.park n₀ t₀ (by omega) ht₀ hpark hX
    exact park_buf (f := ⟨sp, p, cura, q56, reg t₀.st.data .r13⟩) HP hB ht₀ hr₀ rfl hpark rfl hb0 m hm hbk hst hN
      hmN

end

end ProverAsm.Threads.Pool
