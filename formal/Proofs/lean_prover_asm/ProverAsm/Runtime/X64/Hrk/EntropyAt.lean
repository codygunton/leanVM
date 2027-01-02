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

- **`EntropyEndless t p e m`**: `t` enters the function at `p`, and after each place there is one more request from its code, with RSP as in the invocation entered at `p` (`OwnRsp`), with a result that asks for the same call again;
- **`hashmap_random_keys_ends`**: the leaf with contracts that say nothing of how often a library may ask again (`HrkCalls`). `G` then has `EntropyEndless` too, at the place of the entry. `hashmap_random_keys_later`: with `HrkLibc`, whose `Retries` leaves no such case;
- **`EntropyBlocked t p m k`**: at `k` a request from the code of the function entered at `p`, on its stack frame, that has no return in `t`. **`hashmap_random_keys_on`**: the leaf with contracts that say of a request only what holds if it returns (`HrkCallsOn`); `G` then has `EntropyBlocked` too.
  `BlockedAt.not_of_comes`: where the calls return, there is no such request;
- `EntropyAt.request`: the one failed request behind the stop, with its places; `EntropyAt.none`, `EntropyAt.none_failed`: an execution that comes to the same stop state with no request, or with none that failed, is not in `EntropyAt`.

**Not said**: that no other request stands between a failed one and the stop; in `device` with a fallback, which of the two requests stands first; that no other invocation is entered between `p` and `k`.

In `EntropyEndless`: that nothing else comes between the requests, and that the invocation entered at `p` has not returned before one of them. The contracts say nothing of the states inside a library call.

**Open**: `HrkCalls`, or `HrkLibc` with `Retries`: that each single call returns; `HrkCallsOn` does not ask this; and the bytes of the path's constant at the entry (`PathMaskAt`).
-/

namespace ProverAsm.Runtime.Hrk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.DispKit (Trace Later later_of_eventually BackFrom CallThen)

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

/-- **At the place `i` the execution `t` makes a request from one of the places `A` with RSP in `Z`, and at a later place `j` it is at the request's return with a result that asks for the same call again.** -/
def AsksAt [Host] (t : Nat → MachineState) (A : Label → Int64 → Prop) (Z : BitVec 64 → Prop) (e : BitVec 64) (i : Nat) : Prop :=
  ∃ (l : Label) (c r : MachineData) (j : Nat), i < j ∧ A l (retOf c) ∧ Z (rspOf c) ∧ t i = ⟨c, Kraken.label! l⟩ ∧ t j = ⟨r, retOf c⟩ ∧ rspOf r = rspOf c + 8#64 ∧ Asks e l r

/-- **At the place `i` the execution `t` makes a request from one of the places `A`, with RSP in `Z`, and no later place is a return of it.** -/
def BlockedAt [Host] (t : Nat → MachineState) (A : Label → Int64 → Prop) (Z : BitVec 64 → Prop) (i : Nat) : Prop :=
  ∃ (l : Label) (c : MachineData), A l (retOf c) ∧ Z (rspOf c) ∧ t i = ⟨c, Kraken.label! l⟩ ∧ ∀ j, i < j → ¬ BackFrom c (t j)

/-- `AsksAt`, where `K` holds of the request's function and its entry. -/
def AsksIn [Host] (K : Label → MachineData → Prop) (t : Nat → MachineState) (A : Label → Int64 → Prop) (Z : BitVec 64 → Prop) (e : BitVec 64) (i : Nat) : Prop :=
  ∃ (l : Label) (c r : MachineData) (j : Nat), K l c ∧ i < j ∧ A l (retOf c) ∧ Z (rspOf c) ∧ t i = ⟨c, Kraken.label! l⟩ ∧ t j = ⟨r, retOf c⟩ ∧ rspOf r = rspOf c + 8#64 ∧ Asks e l r

/-- `BlockedAt`, where `K` holds of the request's function and its entry. -/
def BlockedIn [Host] (K : Label → MachineData → Prop) (t : Nat → MachineState) (A : Label → Int64 → Prop) (Z : BitVec 64 → Prop) (i : Nat) : Prop :=
  ∃ (l : Label) (c : MachineData), K l c ∧ A l (retOf c) ∧ Z (rspOf c) ∧ t i = ⟨c, Kraken.label! l⟩ ∧ ∀ j, i < j → ¬ BackFrom c (t j)

/-- **A request of the walk**: `__errno_location` can be called in its place, and a `syscall` is one of `getrandom` (318). -/
def LeafCall [Host] (rt : Runtime) (S : Nat) (l : Label) (c : MachineData) : Prop := (∃ σ, CallPre rt S σ c) ∧ (l = "syscall" → reg c .rdi = 318#64)

/-- **`t` enters `hashmap_random_keys` at `p` with `m`, and at `k` it makes a request from this code, on the stack frame of this entry (`OwnRsp`), that has no return.** -/
def EntropyBlocked [Host] (t : Nat → MachineState) (p : Nat) (m : MachineData) (k : Nat) : Prop :=
  ∃ kh ko, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh ∧ NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧ t p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ ∧
    p ≤ k ∧ BlockedAt t (LeafSite kh ko) (OwnRsp m) k

/-- **`t` enters `hashmap_random_keys` at `p` with `m`, and after each place `N` from there on it makes one more request from this code, on the stack frame of the entry with `m` (`OwnRsp`), with a result that asks for the same call again.** -/
def EntropyEndless [Host] (t : Nat → MachineState) (p : Nat) (e : BitVec 64) (m : MachineData) : Prop :=
  ∃ kh ko, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh ∧ NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧ t p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ ∧
    ∀ N, ∃ i, N ≤ i ∧ p ≤ i ∧ AsksAt t (LeafSite kh ko) (OwnRsp m) e i

/-- `EntropyEndless`, where `K` holds of each of these requests. -/
def EndlessFrom [Host] (K : Label → MachineData → Prop) (t : Nat → MachineState) (p : Nat) (e : BitVec 64) (m : MachineData) : Prop :=
  ∃ kh ko, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh ∧ NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧ t p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ ∧
    ∀ N, ∃ i, N ≤ i ∧ p ≤ i ∧ AsksIn K t (LeafSite kh ko) (OwnRsp m) e i

/-- `EntropyBlocked`, where `K` holds of the request. -/
def BlockedFrom [Host] (K : Label → MachineData → Prop) (t : Nat → MachineState) (p : Nat) (m : MachineData) (k : Nat) : Prop :=
  ∃ kh ko, NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code kh ∧ NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko ∧ t p = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ ∧
    p ≤ k ∧ BlockedIn K t (LeafSite kh ko) (OwnRsp m) k

/-- `Later` for a walk that has kept the calls `F`: it speaks of those times in `B` at which `t` has made all of them. -/
def LaterF [Host] (V : Seen) (t : Nat → MachineState) (p : Nat) (A : Label → Int64 → Prop) (X : BitVec 64) (G B : Nat → Prop) (F : Seen) (st : MachineState) : Prop :=
  ∀ i, p ≤ i → t i = st → B i → Seen.Le F (V.sat (KeptAt t p i A X)) → ∃ k, i ≤ k ∧ G k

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

theorem laterF_of_eventually (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {B : Nat → Prop} (hB : ∀ i j, i ≤ j → B i → B j) (h : Eventually (step1 Host.exe) (LaterF V t p A X G B F) s) : LaterF V t p A X G B F s := fun i hp hi hb hF ↦ by
  obtain ⟨j, h1, h2⟩ := h.along_trace ht hbase hi
  obtain ⟨k, h3, h4⟩ := h2 j (Nat.le_trans hp h1) rfl (hB i j h1 hb) (hF.trans (sat_mono fun _ _ _ ⟨hx, ha, a, b, h1', h2', h3', h4'⟩ ↦ ⟨hx, ha, a, b, h1', h2', by omega, h4'⟩))
  exact ⟨k, Nat.le_trans h1 h3, h4⟩

/-- It is `EntropyEndless`. -/
theorem EndlessFrom.endless {K : Label → MachineData → Prop} (h : EndlessFrom K t p e m) : EntropyEndless t p e m :=
  let ⟨kh, ko, a, b, c, h⟩ := h; ⟨kh, ko, a, b, c, fun N ↦ (h N).imp fun _ ⟨h1, h2, l, c, r, j, _, h⟩ ↦ ⟨h1, h2, l, c, r, j, h⟩⟩

/-- **The ends for one given execution.** `B n i`: from the place `i` on, `n` bounds the results that ask again. `C n j`: the same at such a result, before it is counted. `com`: a call comes to a return as its contract says, or `G` has its place. -/
theorem keeps_at (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} {K : Label → MachineData → Prop} {Z : BitVec 64 → Prop} (hZ : ∀ s, Z s → s + 8#64 ≠ X) {B C : Nat → Nat → Prop}
    (com : ∀ {st P l} i, p ≤ i → t i = st → st.pc = Kraken.label! l → A l (retOf st.data) → Z (rspOf st.data) → (l = "syscall" → reg st.data .rdi = 318#64) → Cm st P → K l st.data ∧ ((∃ j, i ≤ j ∧ P (t j)) ∨ G i))
    (hB : ∀ n i j, i ≤ j → B n i → B n j) (hC : ∀ n i j, i ≤ j → C n i → C n j)
    (drop : ∀ n i, C n i → B n i) (ask : ∀ n i j, p ≤ i → i < j → B n i → AsksIn K t A Z e i → C n j) (start : ∀ {σ d}, rt.Inv σ d → ∀ n, ∃ n', I σ d n' ∧ ∀ i, B n i → B n' i)
    (frame : ∀ {σ : RtState} {m m' : MachineData} {n : Nat}, I σ m.dmem n → (∀ p, σ.own p → m'.dmem.get? p = m.dmem.get? p) → I σ m'.dmem n)
    (down : ∀ {σ σ' d d' n} i, U σ d σ' d' → I σ d n → C n i → ∃ n' < n, I σ' d' n' ∧ B n' i) :
    Keeps rt Cm U I V A e Z (fun n ↦ LaterF V t p A X G (B n)) (fun n ↦ LaterF V t p A X G (C n)) where
  up hl _ h i hp hi hb hF := h i hp hi hb (hl.trans hF)
  start hi n := (start hi n).imp fun _ h ↦ ⟨h.1, fun _ _ h' i hp hi hb hF ↦ h' i hp hi (h.2 i hb) hF⟩
  frame := frame
  down hu hi h := .done _ fun i hp hs hc hF ↦ let ⟨n', h1, h2, h3⟩ := down i hu hi hc; laterF_of_eventually ht hbase (hB n') (h n' h1 h2) i hp hs h3 hF
  call {n l F st P} hl hA hx hn h hc := by
    refine .done _ fun i hp hi hb hF ↦ ?_
    obtain ⟨hK, hc'⟩ := com i hp hi hl hA hx hn h
    rcases hc' with ⟨j, hij, h1, h2, h3⟩ | hg
    swap
    · exact ⟨i, Nat.le_refl _, hg⟩
    have hne : i ≠ j := fun h ↦ by
      subst h
      rw [hi] at h2
      bv_omega
    have hs : st = ⟨st.data, Kraken.label! l⟩ := by rw [← hl]
    have hr : t j = ⟨(t j).data, retOf st.data⟩ := by rw [← h1]
    have hk : KeptAt t p j A X l st.data (t j).data := ⟨by rw [h2]; exact hZ _ hx, hA, i, j, hp, by omega, by omega, hi.trans hs, hr⟩
    have hF' := (hF.trans (sat_mono (V := V) fun _ _ _ ⟨hx, ha, a, b, h1', h2', h3', h4'⟩ ↦ (⟨hx, ha, a, b, h1', h2', by omega, h4'⟩ : KeptAt t p j A X _ _ _))).sup (one_sat hk)
    have hc := hc (t j) h1 ⟨h2, h3⟩
    obtain ⟨k, h4, h5⟩ : ∃ k, j ≤ k ∧ G k := by
      by_cases ha : Asks e l (t j).data
      · have hj := ask n i j hp (by omega) hb ⟨l, _, _, j, hK, by omega, hA, hx, hi.trans hs, hr, h2, ha⟩
        exact laterF_of_eventually ht hbase (hC n) (hc _ (fun _ _ h i hp hi hb hF ↦ h i hp hi (drop n i hb) hF) fun _ _ _ h ↦ h) j (Nat.le_trans hp hij) rfl hj hF'
      · exact laterF_of_eventually ht hbase (hB n) (hc _ (fun _ _ h ↦ h) fun h ↦ absurd h ha) j (Nat.le_trans hp hij) rfl (hB n i j hij hb) hF'
    exact ⟨k, Nat.le_trans hij h4, h5⟩

/-- **With contracts by which each call returns, no request is without a return.** -/
theorem BlockedAt.not_of_comes (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) {Z : BitVec 64 → Prop} {i : Nat} (h : ∀ (l : Label) (c : MachineData), A l (retOf c) → Z (rspOf c) → t i = ⟨c, Kraken.label! l⟩ → Eventually (step1 Host.exe) (BackFrom c) ⟨c, Kraken.label! l⟩) : ¬ BlockedAt t A Z i := fun ⟨l, c, h1, h2, h3, h4⟩ ↦ by
  obtain ⟨j, h5, h6⟩ := (h l c h1 h2 h3).along_trace ht hbase h3
  refine h4 j (Nat.lt_of_le_of_ne h5 fun h ↦ ?_) h6
  have h7 := h6.2
  rw [← h, h3] at h7
  bv_omega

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

/-- The walk of the leaf on one given execution, for each bound of the results that ask again. -/
private theorem leaf_later {Cm : CallRel} {U : AskRel} {I : RtState → DataMem → Nat → Prop} (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkCallsWith rt Cm U S0 e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hm : LeafPre rt S σ m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ i k, p ≤ i → i ≤ k → (PathMaskAt m.dmem → EntropyAt t i V e m k) → AtEntropyFailure (t k) → G k) {i : Nat} (hi : p ≤ i) (hs : t i = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩) {B C : Nat → Nat → Prop} {q : Nat} (hq : B q i)
    (hK : ∀ G' : Nat → Prop, (∀ k, i ≤ k → G k → G' k) → Keeps rt Cm U I V (LeafSite k ko) e (OwnRsp m) (fun n ↦ LaterF V t i (LeafSite k ko) (stopRsp m) G' (B n)) (fun n ↦ LaterF V t i (LeafSite k ko) (stopRsp m) G' (C n)))
    (hB : ∀ i j, i ≤ j → B q i → B q j) : ∃ k, i ≤ k ∧ G k := by
  have hX : Main.Ends Cm U I V (LeafSite k ko) e rt S σ m k (fun n ↦ LaterF V t i (LeafSite k ko) (stopRsp m) (fun k ↦ i ≤ k ∧ G k) (B n)) (fun n ↦ LaterF V t i (LeafSite k ko) (stopRsp m) (fun k ↦ i ≤ k ∧ G k) (C n)) := { hK _ (fun _ h1 h2 ↦ ⟨h1, h2⟩) with
    ret := fun h1 h2 h3 ↦ .done _ fun j hj hs _ _ ↦ by
      obtain ⟨k, h4, h5⟩ := later_of_eventually ht hbase (K _ h1 h2 h3) j (Nat.le_trans hi hj) hs
      exact ⟨k, h4, Nat.le_trans hj h4, h5⟩
    stop := fun {n F st} h hx ↦ .done _ fun j hj hst _ hF ↦ by
      subst hst
      have hc : Seen.Le F (V.placed t i (LeafSite k ko) j) := hF.trans (sat_mono fun l c r ⟨hx', ha, a, b, h1, h2, h3, h4, h5⟩ ↦ ⟨ha, a, b, h1, h2, by
        rcases Nat.lt_or_ge b j with h | h
        · exact h
        · obtain rfl : b = j := by omega
          exact absurd (by rw [← hx, h5]) hx', h4, h5⟩)
      exact ⟨j, Nat.le_refl _, hj, hG i j hi hj (fun hpm ↦ h.elim (fun h ↦ .fatal hp hpo hs h.1 h.2.1 (h.2.2.mono hc)) fun h ↦ .device hp hpo hs h.1 h.2.1 ((h.2.2 hpm).mono hc))
        ⟨k, hp, h.imp (fun h ↦ ⟨h.1, h.2.1⟩) fun h ↦ ⟨h.1, h.2.1⟩⟩⟩ }
  obtain ⟨k, h1, -, h2⟩ := laterF_of_eventually ht hbase hB (Main.main_ok (st := ⟨m, _⟩) (F := .none) hS hp hpn hpd hpo hpi leafSites hL (OnceWalk.onceCallCont_spec hpc) (hp.label (j := 0) rfl)
    ⟨Base.of_pre hm, hm.2.2.1.1⟩ hX) i (Nat.le_refl _) hs hq none_le
  exact ⟨k, h1, h2⟩

/-- The leaf on one given execution, with no word on how often a library may ask again, for each kind `Cm` of contract by which a call returns or its place is in `G`. -/
private theorem leaf_ends {Cm : CallRel} {Kq : Label → MachineData → Prop} (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkCallsWith rt Cm (fun _ _ _ _ ↦ True) S0 e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hm : LeafPre rt S σ m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ i k, p ≤ i → i ≤ k → (PathMaskAt m.dmem → EntropyAt t i V e m k) → AtEntropyFailure (t k) → G k)
    (hE : ∀ i, p ≤ i → EndlessFrom Kq t i e m → G i)
    (com : ∀ {i st P l} j, p ≤ i → t i = ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ → i ≤ j → t j = st → st.pc = Kraken.label! l → LeafSite k ko l (retOf st.data) → OwnRsp m (rspOf st.data) → (l = "syscall" → reg st.data .rdi = 318#64) → Cm st P → Kq l st.data ∧ ((∃ j', j ≤ j' ∧ P (t j')) ∨ G j)) :
    Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := by
  intro i hi hs
  by_cases he : EndlessFrom Kq t i e m
  · exact ⟨i, Nat.le_refl _, hE i hi he⟩
  -- `N`: from there on no result asks again.
  obtain ⟨N, hN⟩ : ∃ N, ∀ j, N ≤ j → i ≤ j → ¬ AsksIn Kq t (LeafSite k ko) (OwnRsp m) e j := Classical.byContradiction fun h ↦ he ⟨k, ko, hp, hpo, hs, fun N ↦ Classical.byContradiction fun h' ↦ h ⟨N, fun j h1 h2 h3 ↦ h' ⟨j, h1, h2, h3⟩⟩⟩
  exact leaf_later (I := fun _ _ _ ↦ True) hS hp hpn hpd hpo hpi hpc hL ht hbase hm K hG hi hs (B := fun n i ↦ N ≤ i + n) (C := fun n i ↦ n ≠ 0 ∧ N ≤ i + (n - 1)) (q := N) (Nat.le_add_left _ _)
    (fun _ hG' ↦ keeps_at ht hbase (fun _ ↦ Main.own_ne) (fun j hj h1 h2 h3 h4 h5 h ↦ (com j hi hs hj h1 h2 h3 h4 h5 h).imp_right (.imp_right (hG' j hj))) (fun _ _ _ _ _ ↦ by omega) (fun _ _ _ _ _ ↦ by omega) (fun _ _ _ ↦ by omega) (fun _ i _ h1 _ _ h3 ↦ by have := Nat.lt_of_not_ge fun h ↦ hN i h h1 h3; omega) (fun _ n ↦ ⟨n, trivial, fun _ h ↦ h⟩) (fun _ _ ↦ trivial)
      fun {_ _ _ _ n} _ _ _ h ↦ ⟨n - 1, by omega, trivial, h.2⟩) fun _ _ _ _ ↦ by omega

/-- **The leaf in one given execution, with no word on how often a library may ask again**: from its entry `t` comes to a place with `G`, where `G` has the places of a refusal and an entry after which the requests are asked again for ever. -/
theorem hashmap_random_keys_ends (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkCalls rt S0 e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ i k, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k)
    (hE : ∀ i, p ≤ i → EntropyEndless t i e m → G i) : Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  leaf_ends hS hp hpn hpd hpo hpi hpc hL ht hbase hm K (fun i k h1 h2 h _ ↦ hG i k h1 h2 (h hpm)) (Kq := fun _ _ ↦ True) (fun i hi h ↦ hE i hi h.endless) fun _ _ _ _ h _ _ _ _ hc ↦ ⟨trivial, .inl (hc.along_trace ht hbase h)⟩

/-- **The leaf in one given execution, where a request may also have no return** (`HrkCallsOn`): `G` then has the place of such a request too (`EntropyBlocked`). -/
theorem hashmap_random_keys_on (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkCallsOn t rt S0 e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ i k, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k)
    (hE : ∀ i, p ≤ i → EntropyEndless t i e m → G i)
    (hB : ∀ i k, p ≤ i → EntropyBlocked t i m k → G k) : Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  leaf_ends hS hp hpn hpd hpo hpi hpc hL ht hbase hm K (fun i k h1 h2 h _ ↦ hG i k h1 h2 (h hpm)) (Kq := fun _ _ ↦ True) (fun i hi h ↦ hE i hi h.endless) fun {i st _ l} j hi hs hj h1 h2 h3 h4 _ hc ↦ .intro trivial <| (hc j h1).imp (fun ⟨j', h5, h6⟩ ↦ ⟨j', Nat.le_of_lt h5, h6⟩) fun h ↦
    hB i j hi ⟨k, ko, hp, hpo, hs, hj, l, st.data, h3, h4, by rw [h1, ← h2], h⟩

/-- **`hashmap_random_keys_on` without the image's constant** (`PathMaskAt`): `G` has the place of each of the two stops, with no cause. Of each request without an answer, or asked again for ever, `LeafCall` is given. -/
theorem hashmap_random_keys_sites (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkCallsOn t rt S0 e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hm : LeafPre rt S σ m)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ k, AtEntropyFailure (t k) → G k) (hE : ∀ i, p ≤ i → EndlessFrom (LeafCall rt S0) t i e m → G i) (hB : ∀ i k, p ≤ i → BlockedFrom (LeafCall rt S0) t i m k → G k) :
    Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ :=
  have hL' : HrkCallsWith rt (fun st P ↦ (∃ σ, CallPre rt S0 σ st.data) ∧ CallThen t st P) (fun _ _ _ _ ↦ True) S0 e V :=
    ⟨hL.errno, fun σ m hm ↦ ⟨⟨σ, hm.2.1⟩, hL.getrandom σ m hm⟩, fun σ m hm ↦ ⟨⟨σ, hm.1⟩, hL.syscall σ m hm⟩, fun σ m hm ↦ ⟨⟨σ, hm.1⟩, hL.read σ m hm⟩, fun σ m hm ↦ ⟨⟨σ, hm.1⟩, hL.open64 σ m hm⟩⟩
  leaf_ends hS hp hpn hpd hpo hpi hpc hL' ht hbase hm K (fun _ k _ _ _ ↦ hG k) hE fun {i st _ l} j hi hs hj h1 h2 h3 h4 h7 hc ↦ .intro ⟨hc.1, h7⟩ <| (hc.2 j h1).imp (fun ⟨j', h5, h6⟩ ↦ ⟨j', Nat.le_of_lt h5, h6⟩) fun h ↦
    hB i j hi ⟨k, ko, hp, hpo, hs, hj, l, st.data, ⟨hc.1, h7⟩, h3, h4, by rw [h1, ← h2], h⟩

/-- **The same where the library's state bounds the results that ask again** (`Retries`): then the requests are not asked again for ever. -/
theorem hashmap_random_keys_later (hS : 832 + S0 ≤ S)
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn) (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc)
    (hL : HrkLibc R S0 e V) (ht : Trace t) (hbase : (t 0).data.fsBase = Host.tp) (hm : LeafPre rt S σ m) (hpm : PathMaskAt m.dmem)
    (K : ∀ r : MachineState, r.pc = retOf m → rspOf r.data = rspOf m + 8#64 → LeafPost rt S σ m r.data → Eventually (step1 Host.exe) (Later t p G) r)
    (hG : ∀ i k, p ≤ i → i ≤ k → EntropyAt t i V e m k → G k) : Later t p G ⟨m, Kraken.label! hashmapRandomKeysLabel⟩ := fun _ hi hs ↦
  leaf_later (I := R.Left) hS hp hpn hpd hpo hpi hpc hL.lowers ht hbase hm K (fun i k h1 h2 h _ ↦ hG i k h1 h2 (h hpm)) hi hs (B := fun _ _ ↦ True) (C := fun _ _ ↦ True) (q := 0) trivial
    (fun _ _ ↦ keeps_at ht hbase (fun _ ↦ Main.own_ne) (K := fun _ _ ↦ True) (fun _ _ h _ _ _ _ hc ↦ ⟨trivial, .inl (hc.along_trace ht hbase h)⟩) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ _ _ ↦ trivial) (fun _ _ _ ↦ trivial) (fun _ _ _ _ _ _ _ ↦ trivial) (fun h _ ↦ (R.total _ _ h).imp fun _ h ↦ ⟨h, fun _ _ ↦ trivial⟩) (fun h h' ↦ R.frame _ _ _ _ h h')
      fun _ hu h _ ↦ let ⟨n', h1, h2⟩ := hu _ h; ⟨n', h1, h2, trivial⟩) fun _ _ _ _ ↦ trivial

/-- **Three `EINTR` and then success, or any finite number**: an execution with no such request after some place is not in `EntropyEndless`. -/
theorem EntropyEndless.not_of_last {N : Nat} (h : ∀ (kh ko i : Nat), N ≤ i → ¬ AsksAt t (LeafSite kh ko) (OwnRsp m) e i) : ¬ EntropyEndless t p e m := fun ⟨_, _, _, _, _, h'⟩ ↦
  let ⟨_, h1, _, h2⟩ := h' N; h _ _ _ h1 h2

end

#guard_axioms keeps_at
#guard_axioms EntropyAt.request
#guard_axioms EntropyAt.none
#guard_axioms EntropyAt.none_failed
#guard_axioms hashmap_random_keys_ends
#guard_axioms hashmap_random_keys_on
#guard_axioms hashmap_random_keys_sites
#guard_axioms BlockedAt.not_of_comes
#guard_axioms hashmap_random_keys_later
#guard_axioms EntropyEndless.not_of_last

end ProverAsm.Runtime.Hrk
