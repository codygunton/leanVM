import ProverX64V3Clmul.Runtime.Threads.Start.Theorem
import ProverX64V3Clmul.Runtime.Threads.Start.BufNew
import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Next
import ProverX64V3Clmul.Runtime.Threads.Pool.Rely

/-!
# A worker's start, one move at a time (threads, the pool's invariant)

The pool's invariant takes a worker's start in a PREFIX form, joined with the invariant by induction on time: at a
move `k` of the worker, the others' keeps are asked only for the moments before `k`, and the move itself is safe and
keeps `F` (`Lift.QuietAt`). `start_safe` asks its rely for the moves before `M` that are not the thread's own; a move
of the thread at `k` needs none of them at `k`, so `start_safe` up to `k + 1` asks them only before `k`.

- `step_born`, `born_spawn`, `born_entry` (the slot's `born`): at a thread's first moment (none at `k`, a thread `t`
  at `k + 1`) the move at `k` was a spawn by the thread `who k`, which made `t` (`Step.spawn`); its buffer is empty,
  its view memory; on x86 (`SpawnOk`) `t` runs at the spawner's RDX with RDI its RCX, its block and stack `L`'s;
- `keepOn_succ`, `countOn_succ`, `boxOn_succ`, `keysHeld_succ`, `noRead_succ`: a premise of `start_safe` up to `k`
  is one up to `k + 1` when the move at `k` is the thread's own;
- `start_move`: `start_safe`'s premises with the others' keeps before `k`, the library's facts up to `k + 1`, no end
  of the start up to `k`, and the thread's move at `k`: the move keeps `F`, and after it the thread runs at a place
  of its start or stands at an end of it.
- `born_bufIn`, `bufIn_own_step`, `start_entries` (`Inv` terms): with `F` the bytes off `O` (the worker's own, its
  box and its handle's count), the buffer is on `O` at birth, a move that keeps `F` keeps it there, and its entries
  (`Gen.SD`'s step) name no tracked byte or leave the tracked bytes as they were on memory; those it buffers are on `O`;
- `start_arrive`, `arrive_endStop`: with the start's phase ghost, the classification's one field at the loop's
  directive 51 (`idle`, `rem` = R13, a worker) makes the arrival `idle` with `rem = 0`, or an end of the process.
-/

namespace ProverAsm.Threads.Start

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

/-! ## A worker's birth -/

section
variable {Lx Mx Bx Gx : Type} {A : Arch Lx Mx Bx Gx}

/-- **A step that makes thread `i` is a spawn by the stepping thread `j`** (`Step.spawn`): `j` ran with an empty
buffer, the spawn made `t` from `j`'s state and memory, and the new memory and library's state are the spawn's. -/
theorem step_born {j i : Nat} {S S' : Sys Lx Mx Bx Gx} (h : Step A j S S') (h0 : S.thr i = none) {t : Thr Lx}
    (h1 : S'.thr i = some t) :
    ∃ tp g l, S.thr j = some tp ∧ tp.mode = .run ∧ S.buf j = [] ∧
      A.spawn tp.tb S.lib (tp.st, S.mem) g (l, S'.mem) (some t) ∧ S'.lib = g ∧
      S'.thr j = some { tp with st := l } ∧ S'.buf i = [] := by
  cases h with
  | spawn j' ht hm hb _ hs =>
    have hij : i ≠ j := by
      rintro rfl
      rw [ht] at h0
      cases h0
    have hi' : i = j' := by
      by_contra hne
      simp [hij, hne, h0] at h1
    subst hi'
    simp only [hij, ↓reduceIte] at h1
    subst h1
    exact ⟨_, _, _, ht, hm, hb, hs, rfl, by simp, by simp⟩
  | _ =>
    exfalso
    simp only [Sys.set] at h1
    split at h1 <;> (try split at h1) <;> simp_all

/-- **A thread's first moment** (none at `k`, `t` at `k + 1`): the move at `k` was `who k`'s spawn of `t`. -/
theorem born_spawn (r : Run A) {i k : Nat} (h0 : (r.s k).thr i = none) {t : Thr Lx}
    (h1 : (r.s (k + 1)).thr i = some t) :
    ∃ tp g l, (r.s k).thr (r.who k) = some tp ∧ tp.mode = .run ∧ (r.s k).buf (r.who k) = [] ∧
      A.spawn tp.tb (r.s k).lib (tp.st, (r.s k).mem) g (l, (r.s (k + 1)).mem) (some t) ∧ (r.s (k + 1)).lib = g ∧
      (r.s (k + 1)).thr (r.who k) = some { tp with st := l } ∧ (r.s (k + 1)).buf i = [] := by
  rcases r.next k with h | h | ⟨-, -, h⟩
  · exact step_born h h0 h1
  · rw [Lift.flush_thr h, h0] at h1
    cases h1
  · rw [h, h0] at h1
    cases h1

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A worker's starting state, from its spawn** (x86, `SpawnOk`): at its first moment `k + 1` its buffer is empty
and its view is memory, which is the spawn's `dmem`; it runs at the start routine (the spawner's RDX) with its
argument (the spawner's RCX) in RDI, the direction flag clear, RSP `8` modulo `16` with its word in the stack of the
thread `i'` of `L` whose block `t` has. What else `start_safe` asks at the entry (`StartMid`: the box, the record,
the thread-locals) is the spawner's, not the spawn's. -/
theorem born_entry {rt : Runtime} {L : PoolLayout} (hSO : SpawnOk Call Spawn rt L) (r : Run (arch lib Call Spawn))
    {i k : Nat} (h0 : (r.s k).thr i = none) {t : Thr MachineState} (h1 : (r.s (k + 1)).thr i = some t) :
    (r.s (k + 1)).buf i = [] ∧ (r.s (k + 1)).view (arch lib Call Spawn) i = (r.s (k + 1)).mem ∧
      ∃ tp, (r.s k).thr (r.who k) = some tp ∧ ∃ i' < L.T, t.tb = L.tb i' ∧ t.mode = .run ∧
        t.st.pc = Int64.ofBitVec (reg (view tp.st (r.s k).mem).data .rdx) ∧
        reg t.st.data .rdi = reg (view tp.st (r.s k).mem).data .rcx ∧ t.st.data.df = false ∧
        (rspOf t.st.data).toNat % 16 = 8 ∧ InRange (L.stack i').1 (L.stack i').2 (rspOf t.st.data) ∧
        InRange (L.stack i').1 (L.stack i').2 (rspOf t.st.data + 7#64) := by
  obtain ⟨tp, g, l, ht, -, -, hs, -, -, hb⟩ := born_spawn r h0 h1
  refine ⟨hb, by simp [Sys.view, hb, Arch.view], tp, ht, (hSO _ _ _ _ _ _ hs.1).2.1 t rfl⟩

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {i n k : Nat} {F : BitVec 64 → Prop}

theorem keepOn_succ {R : DataMem → DataMem → Prop} (h : Lift.KeepOn r i F R n n k) (hIS : Lift.IS r i k) :
    Lift.KeepOn r i F R n n (k + 1) := fun k' h1 h2 hn ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h k' h1 hk hn
  · obtain rfl : k' = k := by omega
    exact absurd hIS hn

theorem countOn_succ {tp : BitVec 64} {o : Nat → Nat} (h : CountOn r i F tp o n k) (hIS : Lift.IS r i k)
    (ho : o (k + 1) = o k) : CountOn r i F tp o n (k + 1) := fun k' h1 h2 hq ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h k' h1 hk hq
  · obtain rfl : k' = k := by omega
    exact ⟨Nat.le_of_eq ho, fun _ ↦ ho, fun hn ↦ absurd hIS hn⟩

theorem boxOn_succ {sp box : BitVec 64} (h : BoxOn r i F sp box n k) (hIS : Lift.IS r i k) :
    BoxOn r i F sp box n (k + 1) := fun k' h1 h2 hq hn ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h k' h1 hk hq hn
  · obtain rfl : k' = k := by omega
    exact absurd hIS hn

theorem keysHeld_succ {K : G → Nat → Prop} (h : KeysHeld r i K n k) (hIS : Lift.IS r i k) :
    KeysHeld r i K n (k + 1) := fun k' h1 h2 hn ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h k' h1 hk hn
  · obtain rfl : k' = k := by omega
    exact absurd hIS hn

theorem dtorsOthers_succ {K : G → Nat → Prop} (h : DtorsOthers r i F K n k) (hIS : Lift.IS r i k) :
    DtorsOthers r i F K n (k + 1) := ⟨h.1, fun k' h1 h2 hq hn ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h.2 k' h1 hk hq hn
  · obtain rfl : k' = k := by omega
    exact absurd hIS hn⟩

theorem boxOthers_succ {sp box : BitVec 64} {B : G → BitVec 64 → Nat → Prop} (h : BoxOthers r i F sp box B n k)
    (hIS : Lift.IS r i k) : BoxOthers r i F sp box B n (k + 1) := ⟨h.1, fun k' h1 h2 hq hn ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h.2 k' h1 hk hq hn
  · obtain rfl : k' = k := by omega
    exact absurd hIS hn⟩

theorem noRead_succ {L : PoolLayout} {box : BitVec 64} (h : StartNoRead r i F L box n k) (hIS : Lift.IS r i k) :
    StartNoRead r i F L box n (k + 1) := fun k' h1 h2 hn ↦ by
  rcases Nat.lt_or_ge k' k with hk | hk
  · exact h k' h1 hk hn
  · obtain rfl : k' = k := by omega
    exact absurd hIS hn

end

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **A worker's move in its start, from the prefix before it** (`start_safe` up to `k + 1`): `start_safe`'s premises
at the thread's entry `n`, the others' keeps (`KeepOn`, `CountOn`, `BoxOn`, `KeysHeld`, `DtorsOthers`, `BoxOthers`,
`StartNoRead`) before `k` only, the library's facts (`Lg`, `BoxNotLib`) up to `k + 1`, the others' references kept by
the thread's own move (`ho`), and no end of the start up to `k`: the thread's move at `k` keeps `F`
(`Lift.QuietAt`), and after it the thread runs at a place of its start (`DrainWalk.RunsAt`, `StartPlace`) or stands at
an end of its start (`StartEnd`). -/
theorem start_move {rt : Runtime} {L : PoolLayout} {S0 : Sys MachineState DataMem Ent G} {Lg : G → Prop}
    {R : DataMem → DataMem → Prop} {F : BitVec 64 → Prop} {B : G → BitVec 64 → Nat → Prop}
    {K : G → Nat → Prop}
    (hok : ∀ g, Lg g → Call.ok g)
    (hspL : ∀ tb g st g' st' o, Spawn tb g st g' st' o → lib st.pc)
    (hspM : ∀ tb g st g' st' o, Spawn tb g st g' st' o → ¬ MemPc st.pc)
    (hspO : ∀ tb g st g' st' o, Spawn tb g st g' st' o →
      ¬ StartPc st.pc ∧ st.pc ≠ Kraken.label! "__tls_get_addr" ∧ st.pc ≠ Kraken.label! glibcAlloc.free)
    (hln : CxaThreadAtexitLinked)
    {kts kst klz ks kh kr kd kg kl ki ko kc : Nat}
    (hkts : Placed ProverX64V3Clmul.Runtime.ThreadStart.code kts) (hkst : Placed tlsStubCode kst)
    (hklz : Placed ProverX64V3Clmul.Runtime.LazyKeyLazyInit.code klz)
    (hks : Placed ProverX64V3Clmul.Pool.Closure0Closure1Shim.code ks)
    (hkh : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure0.code kh)
    (hkr : Placed ProverX64V3Clmul.Runtime.Register.code kr)
    (hkd : Placed ProverX64V3Clmul.Runtime.SpawnHooksDrop.code kd)
    (hkg : Placed ProverX64V3Clmul.Runtime.DropBoxFnOnceSlice.code kg)
    (hkl : Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code kl)
    (hki : Placed ProverX64V3Clmul.Std.GetOrInitClosure0.code ki)
    (hko : Placed ProverX64V3Clmul.Isa.OnceCall.code ko)
    (hkc : Placed ProverX64V3Clmul.Runtime.ThreadCellInitClosure.code kc)
    (hkrT : ¬ lib (Host.addrOf (kr + ProverX64V3Clmul.Runtime.Register.code.length)))
    (hTh : ThreadsAt lib Call Spawn L S0) (hC : LibContracts rt Call lib L.errnoOff B K)
    (hO : OwnApart Call (ThreadsOwn L))
    (r : Run (arch lib Call Spawn)) (hr0 : r.s 0 = S0)
    {i n k : Nat} {t0 : Thr MachineState} {sp box tp dp p wp np : BitVec 64} {x0 num nl : Nat} {o : Nat → Nat}
    (hnk : n ≤ k)
    (hy : StartHyp Call Lg R tp (StartKept L i box tp dp p wp np nl num) (StartWr L i box tp wp num))
    (hFW : ∀ q, StartWr L i box tp wp num q → ¬ F q) (hx0 : x0 + 3 < 2 ^ 63)
    (hal : (addrOf dtorsKeyLabel).toNat % 8 = 0)
    (ht0 : (r.s n).thr i = some t0) (hrun : t0.mode = .run)
    (hstk : StartStackIn L i rt sp) (hfit : StartTlsFit)
    (hap : StartStackApart L i rt sp box tp dp p wp np nl num)
    (hca : StartCountApart L i box tp dp p wp np nl num) (hba : StartBoxApart box dp p np nl)
    (hwa : StartWordsApart L i t0.tb box tp dp p wp np nl num)
    (hmid : StartMid rt sp t0.tb box tp dp p wp np num nl (o n) (view t0.st ((r.s n).view (arch lib Call Spawn) i))
      ((r.s n).view (arch lib Call Spawn) i))
    (hox : o n ≤ x0) (hgot : StackGotApart rt sp)
    -- the others' keeps, before `k` only
    (hk : Lift.KeepOn r i F R n n k) (hcnt : CountOn r i F tp o n k) (hbo : BoxOn r i F sp box n k)
    (hkeys : KeysHeld r i K n k) (hdo : DtorsOthers r i F K n k) (hbx : BoxOthers r i F sp box B n k)
    (hnr : StartNoRead r i F L box n k)
    -- the library's facts, up to `k + 1`
    (hLg : ∀ j, j ≤ k + 1 → Lg (r.s j).lib) (hbl : BoxNotLib r i sp box n (k + 1))
    -- the thread's own move at `k`, and no end of its start up to `k`
    (hIS : Lift.IS r i k) (ho : o (k + 1) = o k)
    (hno : ∀ j, n ≤ j → j ≤ k → ∀ t', (r.s j).thr i = some t' →
      ¬ StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s j).view (arch lib Call Spawn) i))) :
    Lift.QuietAt r i F k ∧
      ((DrainWalk.RunsAt r i n (F := F) (k + 1) ∧ ∃ t', (r.s (k + 1)).thr i = some t' ∧ Start.StartPlace lib t'.st.pc) ∨
        ∃ t', (r.s (k + 1)).thr i = some t' ∧ t'.mode = .run ∧
          StartEnd lib sp t0.tb p wp tp x0 num (view t'.st ((r.s (k + 1)).view (arch lib Call Spawn) i))) := by
  have hs := start_safe hok hspL hspM hspO hln hkts hkst hklz hks hkh hkr hkd hkg hkl hki hko hkc hkrT hTh hC hO r
    hr0 hLg (Nat.le_succ_of_le hnk) hy hFW hx0 hal ht0 hrun hstk hfit hap hca hba hwa hmid (keepOn_succ hk hIS) hox
    (countOn_succ hcnt hIS ho) (boxOn_succ hbo hIS) hbl (dtorsOthers_succ hdo hIS) (keysHeld_succ hkeys hIS) hgot
    (boxOthers_succ hbx hIS) (noRead_succ hnr hIS)
  rcases hs with ⟨hra, hpl⟩ | ⟨n', h1, h2, hq, -, t', ht', hr', he⟩
  · exact ⟨hra.1 k hnk (Nat.lt_succ_self k) hIS, .inl ⟨hra, hpl⟩⟩
  · obtain rfl : n' = k + 1 := by
      by_contra hne
      exact hno n' h1 (by omega) t' ht' he
    exact ⟨hq k hnk (Nat.lt_succ_self k) hIS, .inr ⟨t', ht', hr', he⟩⟩

end

end ProverAsm.Threads.Start

namespace ProverAsm.Threads.Inv

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64

section
variable [Host] {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}
  {r : Run (arch lib Call Spawn)} {i k : Nat} {O : BitVec 64 → Prop}

/-- **The slot's birth case** (`Rn`'s buffer clause at the first moment): a thread's buffer at its first moment
holds no entry, so it is on any `O`. -/
theorem born_bufIn (h0 : (r.s k).thr i = none) {t : Thr MachineState} (h1 : (r.s (k + 1)).thr i = some t) :
    Pool.BufIn r i (k + 1) O := fun e he ↦ by
  rw [Start.buf_new r h0 h1] at he
  cases he

/-- **A move that keeps the bytes off `O` keeps the thread's buffer on `O`**: its own step buffers no entry naming a
byte off `O` (`Lift.QuietAt`'s buffer clause), and another thread's move or a flush adds no entry to it. -/
theorem bufIn_own_step (hb : Pool.BufIn r i k O) (hq : Lift.IS r i k → Lift.QuietAt r i (fun q ↦ ¬ O q) k) :
    Pool.BufIn r i (k + 1) O :=
  Pool.bufIn_next hb fun hIS e he ↦ ((hq hIS).2 e he).imp id fun h y hy ↦ Classical.not_not.mp (h y hy)

/-- **The entries of a worker's move in its start** (`Gen.SD`'s step at `k`, from `t.st` with the library's state
`g` after it), `O` the bytes the worker may buffer (its own, its box and its handle's count: `F := ¬ O` in
`start_move`), the move keeping the bytes off `O` and the worker's buffer on `O` at `k`: its buffer stays on `O`;
the entries name no tracked byte, or (its buffer empty, the step on memory) the tracked bytes stay on memory; and in a
buffering step (`SD`'s first case) the entries it buffers are on `O`. Premises: the tracked bytes are off `O` and off
the library's after the move, and an entry that lands at once names no tracked byte (`Classified.now`). -/
theorem start_entries {P : Gen.Site} {R : Gen.Rd DataMem Ent}
    (hRby : ∀ m q, R.byte m q = m.get? q) (hRbs : ∀ e, R.bytes e = e.bytes)
    (hq : Lift.QuietAt r i (fun q ↦ ¬ O q) k) (hb : Pool.BufIn r i k (O))
    (hTrk : ∀ x, P.Trk x → ¬ O x) (hTl : ∀ x, P.Trk x → ¬ Call.own (r.s (k + 1)).lib x)
    {s : MachineState} {g : G} {es : List Ent}
    (hnow : ∀ e ∈ es, (arch lib Call Spawn).now s g e = true → ∀ x, R.Names e x → ¬ P.Trk x)
    (hsd : Gen.SD (arch lib Call Spawn) (r.s k) (r.s (k + 1)) i s g es) :
    Pool.BufIn r i (k + 1) (O) ∧
      (Gen.Off R P.Trk es ∨ Gen.Agree R P.Trk ((arch lib Call Spawn).view ((r.s k).view (arch lib Call Spawn) i) es)
        ((r.s k).view (arch lib Call Spawn) i)) ∧
      ((r.s (k + 1)).buf i = (if ((arch lib Call Spawn).held s g es).isEmpty then (r.s k).buf i
          else (r.s k).buf i ++ [(arch lib Call Spawn).held s g es]) →
        ∀ e ∈ (arch lib Call Spawn).held s g es, ∀ x, R.Names e x → O x) := by
  have hb' : Pool.BufIn r i (k + 1) (O) := fun e he y hy ↦
    ((hq.2 e he).elim (fun h ↦ hb e h y hy) fun h ↦ Classical.not_not.mp (h y hy))
  -- an entry the step buffers is in the buffer after it, so on the worker's own bytes
  have hheld : (r.s (k + 1)).buf i = (if ((arch lib Call Spawn).held s g es).isEmpty then (r.s k).buf i
      else (r.s k).buf i ++ [(arch lib Call Spawn).held s g es]) →
      ∀ e ∈ (arch lib Call Spawn).held s g es, ∀ x, R.Names e x → O x := fun hbuf e he x ⟨y, hy, hx⟩ ↦ by
    have hin : e ∈ ((r.s (k + 1)).buf i).flatten := by
      rw [(Gen.held_flat hbuf).1]
      exact List.mem_append_right _ he
    rw [hRbs] at hy
    exact hx ▸ hb' e hin y hy
  rcases hsd.2 with ⟨-, -, hbuf⟩ | ⟨h0, hm, h0'⟩
  · refine ⟨hb', .inl fun e he x hx ht ↦ ?_, hheld⟩
    by_cases hn : (arch lib Call Spawn).now s g e = true
    · exact hnow e he hn x hx ht
    · exact hTrk x ht (hheld hbuf e (List.mem_filter.mpr ⟨he, by simpa using hn⟩) x hx)
  · refine ⟨hb', .inr fun x ht ↦ ?_, hheld⟩
    have hv : (r.s k).view (arch lib Call Spawn) i = (r.s k).mem := by
      simp [Sys.view, h0, Arch.view]
    have hv' : (r.s (k + 1)).view (arch lib Call Spawn) i = (r.s (k + 1)).mem := by
      simp [Sys.view, h0', Arch.view]
    rw [hRby, hRby, hv, ← hm, ← hv']
    have := hq.1 x ⟨hTrk x ht, hTl x ht⟩
    rwa [hv] at this

/-- **A worker's arrival at the end of its start, as the classification reads it** (`l` the worker's state, `m` its
view): with `C` reading the pool loop's directive 51 (the first generation load) as `idle`, the remembered
generation R13 and a worker's kind, the one end of the start that is not a stop (`StartEnd.ready`, R13 `0`) is at
`idle` with `rem` `0`; the others are ends of the process (`handle_alloc_error` as `AbortStop`, a refused key, the C
library's fatal end on the view). So no premise on `C` at the start's other places is needed when the start's phase
is ghost (as a claim's is). -/
theorem start_arrive {C : Gen.Cls MachineState} {l : MachineState} {m : DataMem} {sp tb p wp tp : BitVec 64}
    {x0 num : Nat}
    (h51 : ∀ l k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k → l.pc = Host.addrOf (k + 51) →
      C.ph l = some .idle ∧ C.rem l = (reg l.data .r13).toNat ∧ C.wk l = true)
    (he : Start.StartEnd lib sp tb p wp tp x0 num (view l m)) :
    (C.ph l = some .idle ∧ C.rem l = 0 ∧ C.wk l = true) ∨ AbortStop l ∨ ProverAsm.Runtime.Spawn.StartRefused l ∨
      FatalStop lib (view l m) := by
  cases he with
  | refused hrf => exact .inr (.inr (.inl hrf))
  | fatal hf => exact .inr (.inr (.inr hf))
  | alloc hal => exact .inr (.inl (.inl ⟨handleAllocErrorLabel, by simp [abortEntries, handleAllocErrorLabel], hal⟩))
  | ready code at_ _ _ r13 =>
    obtain ⟨hph, hrem, hwk⟩ := h51 l _ code at_
    refine .inl ⟨hph, ?_, hwk⟩
    have h0 : reg l.data .r13 = 0#64 := r13
    rw [hrem, h0]
    rfl

/-- **The arrival's stops on the thread's own state** (`NoStop (EndStop lib)` reads `t.st`): `start_arrive`, with
the C library's fatal end moved from the view `m` to `l`, given that `l` and `m` hold the same return word at RSP
(`FatalStop` reads it; the named premise `hret`). -/
theorem arrive_endStop {C : Gen.Cls MachineState} {l : MachineState} {m : DataMem} {sp tb p wp tp : BitVec 64}
    {x0 num : Nat}
    (h51 : ∀ l k, Placed ProverX64V3Clmul.Pool.Closure0Closure1Closure12.code k → l.pc = Host.addrOf (k + 51) →
      C.ph l = some .idle ∧ C.rem l = (reg l.data .r13).toNat ∧ C.wk l = true)
    (hret : Mem.loadInt m (rspOf l.data) 8 = Mem.loadInt l.data.dmem (rspOf l.data) 8)
    (he : Start.StartEnd lib sp tb p wp tp x0 num (view l m)) :
    (C.ph l = some .idle ∧ C.rem l = 0 ∧ C.wk l = true) ∨ EndStop lib l := by
  rcases start_arrive h51 he with h | h | h | ⟨hpc, hl⟩
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inr h)
  · refine .inr (.inl (.inr ⟨hpc, ?_⟩))
    have e : retOf (view l m).data = retOf l.data := by
      simp only [retOf, X64.view, rspOf] at hret ⊢
      rw [hret]
    rwa [e] at hl

end

end ProverAsm.Threads.Inv
