module

public import ProverAsm.Runtime.X64.Hrk.EntropyArms
public import ProverX64V3Clmul.Runtime.Trace
import ProverAsm.Heavy

/-!
# A stop of `hashmap_random_keys` in one given execution, with the place of each failed request

`EntropyArm` says that a request of the invocation returned with a failure, and that the machine can go from this return to the stop. It does not say where these states are in an execution that is given. Here `t` is one modeled execution
(`Trace`), and each state has its place in it:

- `Seen.placed V t p A k`: the calls of `V` that `t` makes between the places `p` and `k`: at a place `i ≥ p` it is at the call's entry, at a later one `j` it is at the call's return, and `j < k`;
- **`EntropyAt t p V e m k`**: at the place `k` the invocation that `t` entered from `m` at the place `p` is at one of its two stops, and the failed requests which are its cause are in `Seen.placed`. So for each of them `p ≤ i < j < k`;
- **`hashmap_random_keys_later`**: the leaf used with what follows its return, in one given execution. If the walk goes on from each return, then from each time at which `t` enters the function it comes to a place with `G`, where `G` has at least the places of
  `EntropyAt`.

- `EntropyAt.request`: the one failed request behind the stop, with its places; `EntropyAt.none`, `EntropyAt.none_failed`: an execution that comes to the same stop state with no request, or with none that failed, is not in `EntropyAt`.

**Not said**: that no other request stands between a failed one and the stop; in `device` with a fallback, which of the two requests stands first; that no other invocation is entered between `p` and `k`.

**Open**: `HrkLibc` with `Retries`, and the bytes of the path's constant at the entry (`PathMaskAt`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Trace Later later_of_eventually)

@[expose] public section

/-- The calls of `V` with `C`. -/
def Seen.sat (V : Seen) (C : Label → MachineData → MachineData → Prop) : Seen where
  getrandom m m' := V.getrandom m m' ∧ C "getrandom" m m'
  syscall m m' := V.syscall m m' ∧ C "syscall" m m'
  read m m' := V.read m m' ∧ C "read" m m'
  open64 m m' := V.open64 m m' ∧ C "open64" m m'

/-- **The call of `l` from `m`, with the return `m'`, stands in `t` between `p` and `k`**: its entry at `i`, its return at `j`, `p ≤ i < j < k`, from one of the places `A` of the code. -/
def CallAt [Host] (t : Nat → MachineState) (p k : Nat) (A : Label → Int64 → Prop) (l : Label) (m m' : MachineData) : Prop :=
  A l (retOf m) ∧ ∃ i j, p ≤ i ∧ i < j ∧ j < k ∧ t i = ⟨m, Kraken.label! l⟩ ∧ t j = ⟨m', retOf m⟩

/-- **The calls of `V` that `t` makes between `p` and `k`.** -/
def Seen.placed [Host] (V : Seen) (t : Nat → MachineState) (p : Nat) (A : Label → Int64 → Prop) (k : Nat) : Seen := V.sat (CallAt t p k A)

/-- **At the place `k` of `t` one of the two stops of `hashmap_random_keys` stands, after its entry at the place `p` with `m`**, with the requests that failed between the two places. -/
inductive EntropyAt [Host] (t : Nat → MachineState) (p : Nat) (V : Seen) (e : BitVec 64) (m : MachineData) (k : Nat) : Prop
  /-- `getrandom` failed with an error for which std has no fallback. -/
  | fatal {kh ko : Nat} (code : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh) (openC : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
      (entry : t p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩) (pc : (t k).pc = Kraken.label! panicFmtLabel) (ret : retOf (t k).data = Host.addrOf (kh + 182)) (cause : Refused (V.placed t p (LeafSite kh ko) k) e)
  /-- `getrandom` was not available, and the device gave no bytes. -/
  | device {kh ko : Nat} (code : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh) (openC : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
      (entry : t p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩) (pc : (t k).pc = Kraken.label! unwrapFailedLabel) (ret : retOf (t k).data = Host.addrOf (kh + 202)) (cause : NoDevice (V.placed t p (LeafSite kh ko) k) e m)

/-- **The one call of `l` from `c` with the return `r` failed, and its failure is the one behind the stop `st`**: at `panic_fmt` a `getrandom` with an error for which std has no fallback, at `unwrap_failed` an `open64` or a `read` of the device. -/
def FailedAt [Host] (V : Seen) (e : BitVec 64) (st : MachineState) (l : Label) (c r : MachineData) : Prop :=
  (st.pc = Kraken.label! panicFmtLabel ∧ Refused (V.one l c r) e) ∨ (st.pc = Kraken.label! unwrapFailedLabel ∧ (OpenFailed (V.one l c r) e ∨ ReadFailed (V.one l c r) e))

/-- A call that `t` has made by the place `i`, with a return whose RSP is not `X`. -/
def KeptAt [Host] (t : Nat → MachineState) (p i : Nat) (A : Label → Int64 → Prop) (X : BitVec 64) (l : Label) (m m' : MachineData) : Prop :=
  rspOf m' ≠ X ∧ CallAt t p (i + 1) A l m m'

/-- `Later` for a walk that has kept the calls `F`: it speaks of those times at which `t` has made all of them. -/
def LaterF [Host] (V : Seen) (t : Nat → MachineState) (p : Nat) (A : Label → Int64 → Prop) (X : BitVec 64) (G : Nat → Prop) (F : Seen) (st : MachineState) : Prop :=
  ∀ i, p ≤ i → t i = st → Seen.Le F (V.sat (KeptAt t p i A X)) → ∃ k, i ≤ k ∧ G k

end

public section

variable [Host] {t : Nat → MachineState} {p : Nat} {V W : Seen} {A : Label → Int64 → Prop} {X : BitVec 64} {G : Nat → Prop} {F : Seen} {s : MachineState} {rt : Runtime} {R : Retries rt}
  {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat} {σ : RtState} {m : MachineData}

omit [Host] in
theorem sat_mono {C C' : Label → MachineData → MachineData → Prop} (h : ∀ l m m', C l m m' → C' l m m') : Seen.Le (V.sat C) (V.sat C') :=
  ⟨fun _ _ ↦ .imp_right (h _ _ _), fun _ _ ↦ .imp_right (h _ _ _), fun _ _ ↦ .imp_right (h _ _ _), fun _ _ ↦ .imp_right (h _ _ _)⟩

omit [Host] in
theorem one_sat {C : Label → MachineData → MachineData → Prop} {l : Label} {c r : MachineData} (h : C l c r) : Seen.Le (V.one l c r) (V.sat C) := by
  constructor <;> rintro _ _ ⟨h1, rfl, rfl, rfl⟩ <;> exact ⟨h1, h⟩

theorem laterF_of_eventually (ht : Trace t) (h : Eventually (step1 Host.exe) (LaterF V t p A X G F) s) : LaterF V t p A X G F s := fun i hp hi hF ↦ by
  obtain ⟨j, h1, h2⟩ := h.along_trace ht hi
  obtain ⟨k, h3, h4⟩ := h2 j (Nat.le_trans hp h1) rfl (hF.trans (sat_mono fun _ _ _ ⟨hx, ha, a, b, h1', h2', h3', h4'⟩ ↦ ⟨hx, ha, a, b, h1', h2', by omega, h4'⟩))
  exact ⟨k, Nat.le_trans h1 h3, h4⟩

/-- **The ends for one given execution.** -/
theorem keeps_at (ht : Trace t) : Keeps V A X (LaterF V t p A X G) where
  up hl _ h i hp hi hF := h i hp hi (hl.trans hF)
  call {l F st P} hl hA hx h hc := by
    refine .done _ fun i hp hi hF ↦ ?_
    obtain ⟨j, hij, h1, h2, h3⟩ := h.along_trace ht hi
    have hne : i ≠ j := fun h ↦ by
      subst h
      rw [hi] at h2
      bv_omega
    have hs : st = ⟨st.data, Kraken.label! l⟩ := by rw [← hl]
    have hr : t j = ⟨(t j).data, retOf st.data⟩ := by rw [← h1]
    have hk : KeptAt t p j A X l st.data (t j).data := ⟨by rw [h2]; exact hx, hA, i, j, hp, by omega, by omega, hi.trans hs, hr⟩
    obtain ⟨k, h4, h5⟩ := laterF_of_eventually ht (hc (t j) h1 ⟨h2, h3⟩) j (Nat.le_trans hp hij) rfl
      ((hF.trans (sat_mono fun _ _ _ ⟨hx, ha, a, b, h1', h2', h3', h4'⟩ ↦ ⟨hx, ha, a, b, h1', h2', by omega, h4'⟩)).sup (one_sat hk))
    exact ⟨k, Nat.le_trans hij h4, h5⟩

omit [Host] in
theorem sat_mem {C : Label → MachineData → MachineData → Prop} {c r : MachineData} :
    ((V.sat C).getrandom c r → C "getrandom" c r) ∧ ((V.sat C).syscall c r → C "syscall" c r) ∧ ((V.sat C).read c r → C "read" c r) ∧ ((V.sat C).open64 c r → C "open64" c r) :=
  ⟨And.right, And.right, And.right, And.right⟩

/-- **Each stop has one failed request at its own places `i < j < k`**: its entry at `i`, its failed return at `j`, the stop at `k`. -/
theorem EntropyAt.request (h : EntropyAt t p V e m k) : ∃ (l : Label) (c r : MachineData) (i j : Nat), p ≤ i ∧ i < j ∧ j < k ∧ t i = ⟨c, Kraken.label! l⟩ ∧ t j = ⟨r, retOf c⟩ ∧
    (l = "getrandom" ∨ l = "syscall" ∨ l = "read" ∨ l = "open64") ∧ FailedAt V e (t k) l c r := by
  cases h with
  | fatal _ _ _ pc _ cause =>
    obtain ⟨v, f, ⟨c, r, h, h1, h2⟩, h3⟩ := cause
    rcases h with ⟨⟨hv, -, i, j, g1, g2, g3, g4, g5⟩, hf⟩ | ⟨⟨hv, -, i, j, g1, g2, g3, g4, g5⟩, hf⟩
    · exact ⟨_, c, r, i, j, g1, g2, g3, g4, g5, .inl rfl, .inl ⟨pc, v, f, ⟨c, r, .inl ⟨⟨hv, rfl, rfl, rfl⟩, hf⟩, h1, h2⟩, h3⟩⟩
    · exact ⟨_, c, r, i, j, g1, g2, g3, g4, g5, .inr (.inl rfl), .inl ⟨pc, v, f, ⟨c, r, .inr ⟨⟨hv, rfl, rfl, rfl⟩, hf⟩, h1, h2⟩, h3⟩⟩
  | device _ _ _ pc _ cause =>
    rcases cause.2 with ⟨c, r, ⟨hv, -, i, j, g1, g2, g3, g4, g5⟩, h⟩ | ⟨c, r, ⟨hv, -, i, j, g1, g2, g3, g4, g5⟩, h⟩
    · exact ⟨_, c, r, i, j, g1, g2, g3, g4, g5, .inr (.inr (.inr rfl)), .inr ⟨pc, .inl ⟨c, r, ⟨hv, rfl, rfl, rfl⟩, h⟩⟩⟩
    · exact ⟨_, c, r, i, j, g1, g2, g3, g4, g5, .inr (.inr (.inl rfl)), .inr ⟨pc, .inr ⟨c, r, ⟨hv, rfl, rfl, rfl⟩, h⟩⟩⟩

/-- **An execution that comes to the same stop with no request between `p` and `k` is refused**, whatever other executions do. -/
theorem EntropyAt.none (h : ∀ i, p ≤ i → i < k → ∀ l : Label, l = "getrandom" ∨ l = "syscall" ∨ l = "read" ∨ l = "open64" → (t i).pc ≠ Kraken.label! l) : ¬ EntropyAt t p V e m k := fun x ↦
  let ⟨_, _, _, i, _, h1, h2, h3, h4, _, h5, _⟩ := x.request; h i h1 (Nat.lt_trans h2 h3) _ h5 (by rw [h4])

/-- **An execution in which each request returns another way is refused too**: where no request has a return with the failure before `k`. -/
theorem EntropyAt.none_failed (h : ∀ i j l c r, p ≤ i → i < j → j < k → t i = ⟨c, Kraken.label! l⟩ → t j = ⟨r, retOf c⟩ → ¬ FailedAt V e (t k) l c r) : ¬ EntropyAt t p V e m k := fun x ↦
  let ⟨l, c, r, i, j, h1, h2, h3, h4, h5, _, h6⟩ := x.request; h i j l c r h1 h2 h3 h4 h5 h6

/-- **The leaf in one given execution, with what follows its return.** -/
theorem hashmap_random_keys_later (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkLibc R S0 e V) (ht : Trace t) (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ i k, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) : Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := by
  intro i hi hs
  have hX : Main.Ends V (LeafSite k ko) e rt S σ m k (LaterF V t i (LeafSite k ko) (stopRsp m) fun k ↦ i ≤ k ∧ G k) := { keeps_at ht with
    ret := fun h1 h2 h3 ↦ .done _ fun j hj hs _ ↦ by
      obtain ⟨k, h4, h5⟩ := later_of_eventually ht (K _ h1 h2 h3) j (Nat.le_trans hi hj) hs
      exact ⟨k, h4, Nat.le_trans hj h4, h5⟩
    stop := fun {F st} h hx ↦ .done _ fun j hj hst hF ↦ by
      subst hst
      have hc : Seen.Le F (V.placed t i (LeafSite k ko) j) := hF.trans (sat_mono fun l c r ⟨hx', ha, a, b, h1, h2, h3, h4, h5⟩ ↦ ⟨ha, a, b, h1, h2, by
        rcases Nat.lt_or_ge b j with h | h
        · exact h
        · obtain rfl : b = j := by omega
          exact absurd (by rw [← hx, h5]) hx', h4, h5⟩)
      exact ⟨j, Nat.le_refl _, hj, hG i j hi hj (h.elim (fun h ↦ .fatal hp hpo hs h.1 h.2.1 (h.2.2.mono hc)) fun h ↦ .device hp hpo hs h.1 h.2.1 ((h.2.2 hpm).mono hc))⟩ }
  obtain ⟨k, h1, -, h2⟩ := laterF_of_eventually ht (Main.main_ok (st := ⟨m, _⟩) (F := .none) hS hp hpn hpd hpo hpi leafSites hL (OnceWalk.onceCallCont_spec hpc) (hp.label (j := 0) rfl)
    ⟨Base.of_pre hm, hm.2.2.1.1⟩ hX) i (Nat.le_refl _) hs none_le
  exact ⟨k, h1, h2⟩

end

#guard_axioms keeps_at
#guard_axioms EntropyAt.request
#guard_axioms EntropyAt.none
#guard_axioms EntropyAt.none_failed
#guard_axioms hashmap_random_keys_later

end ProverAsm.Runtime.Hrk
