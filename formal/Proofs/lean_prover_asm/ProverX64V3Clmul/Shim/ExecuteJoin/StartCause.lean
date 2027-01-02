import ProverX64V3Clmul.Shim.ExecuteJoin.StartSecond
import ProverX64V3Clmul.Runtime.FirstArrival
import ProverX64V3Clmul.Shim.Start
import ProverAsm.Heavy

/-!
# `start` in one execution, with the cause of a failure (x86-64)

**`start_cause`**: in each execution from the call of `start` there is a return with its postcondition, or a failed allocation, or an end in a request for random bytes. If it is the return with the status 4, or a failed allocation, then this execution asked for memory inside the call, and got none.

The theorem on `start` says of a failure only that the host refuses some request (`Host.refuses`). The cause comes from the same theorem at another host, made from this execution: its library has no refused request, or the cause holds (`Runtime/X64/Cause`).
-/

namespace ProverX64V3Clmul.Shim.ExecuteJoin

open Frozen.P06 (RandomBytesEnd)
open Frozen.P08 (Clear exitHost)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Cause ProverAsm.Statement
open ProverAsm.Model.End (fieldOf)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Runtime.Hrk (CallSpec EntropyAt EntropyEndless HrkCallsOn HrkCallsWith PathMaskAt Seen)
open ProverAsm.Statement.TranscriptTier (InRegions)
open ProverX64V3Clmul.DispKit (BackFrom CallOff Trace first_place haltAt haltAt_first stopLabels)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Shim.StartK

/-- **The cause of a failure**, at the place `j` of the execution `r`, for the call of `start` at `i`: after a return with the status 4, and after a failed allocation, there is a request for memory in `r`, between `i` and `j`, that got none. -/
def StartCaused [Host] (c : Call) (r : Nat → MachineState) (G : Nat → Prop) (i j : Nat) : Prop :=
  (BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data ∧ (fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 = 2 ^ 64 - 1 → ProverAsm.Statement.Closed.NoMemory r i j)) ∨
    (AllocAbort (r j) ∧ ProverAsm.Statement.Closed.NoMemory r i j) ∨ G j

/-- **A status in the slot is the 4, so a request was refused**: `start` has no other status on a valid input. -/
theorem status_refuses [Host] {rt : Runtime} {S : Nat} {SM : BitVec 64 → Prop} {tb : BitVec 64} {σ : RtState} {x : Input} {m m' : MachineData} (hv : ValidInput x) (h : StartPostK shimRepr rt S SM tb σ x m m') (h0 : fieldOf m'.dmem (reg m .rdi) 0 = 2 ^ 64 - 1) : Host.refuses := by
  obtain ⟨_, -, -, -, ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, h⟩, -, h4⟩ := h
  refine h4 ⟨h0, ?_⟩
  rcases hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV) (ProverAsm.Model.Shim.Contents.ofAreas A) o with s | ⟨p, o'⟩
  · rw [hs] at h
    exact h.2.trans (ProverAsm.Model.Shim.start_error_allocFailed hv a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 o s hs)
  · rw [hs] at h
    exact absurd h0 h.1

section
variable [K : Host] {c : Call} {A : List Int64} {r : Nat → MachineState} {V : Seen} {e : BitVec 64} {i n : Nat}

omit K in
/-- **A request that passes no address of `A` comes back**, on the execution from `i` on that stays at its first place at `A`. -/
private theorem callBack_of {st : MachineState} {P : MachineState → Prop} (h : CallOff (· ∈ A) r st P) (hn : (r (i + n)).pc ∈ A) : CallBack (fun j ↦ r (i + min j n)) st P := fun j hj ↦ by
  have h' : CallOff (· ∈ A) (fun j ↦ r (i + j)) st P := fun a ha ↦ (h (i + a) ha).imp
    (fun ⟨b, h1, h2, h3⟩ ↦ ⟨b - i, by omega, by show P (r (i + (b - i))); rwa [show i + (b - i) = b by omega], fun l h4 h5 ↦ h3 (i + l) (by omega) (by omega)⟩) fun h b hb ↦ ⟨(h (i + b) (by omega)).1, fun hl ↦ (h (i + b) (by omega)).2 (by omega)⟩
  exact h'.frozen (n := n) hn j hj

/-- **`start`'s ends with their causes, where the execution comes to an address at which the call ends**: `i + n` is the first such place. It is by the theorem on `start` at the second host, with the sentence on the cause for `Host.refuses`. -/
theorem start_caused (hv : ValidInput c.x) (L : StartHost c.rt c.rt.budget c.tb) (hroom : c.rt.budget + 10608 + Start.fsz ≤ c.S) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hpc : (r i).pc = Kraken.label! startLabel)
    (hpre : StartPreK c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap (r i).data) (hmask : PathMaskAt (r i).data.dmem) (hA : Clear startBodies A) (hret : retOf (r i).data ∈ A) (hfail : ∀ l ∈ allocFailureEntries, Kraken.label! l ∈ A)
    (B : LibraryBeside c.rt c.rt.budget c.tb A r V e) (href : Host.refuses) (hn : (r (i + n)).pc ∈ A) (hmin : ∀ a < n, (r (i + a)).pc ∉ A) : ∃ j, i ≤ j ∧ StartCaused c r (RandomBytesEnd r V e i) i j := by
  have ht : Trace fun j ↦ r (i + j) := fun j ↦ hr (i + j)
  have hh : haltAt (· ∈ A) (fun j ↦ r (i + j)) = fun j ↦ r (i + min j n) := haltAt_first (Bad := (· ∈ A)) (t := fun j ↦ r (i + j)) hn hmin
  have hu1 : @Trace (exitHost A) fun j ↦ r (i + min j n) := hh ▸ ht.haltAt B.back
  let why : Prop := ∃ a, a < n ∧ Refused (r (i + a)) (r (i + (a + 1)))
  let no : MachineState → MachineState → Prop := fun s t ↦ Refused s t ∧ ¬ why
  have hno : ∀ s t, Refused s t → ¬ no s t → why := fun s t h1 h2 ↦ Classical.byContradiction fun h ↦ h2 ⟨h1, h⟩
  have hu2 : @Trace (K.second (· ∈ A) no why) fun j ↦ r (i + min j n) := hu1.second fun j he h ↦ by
    have hj : j < n := Nat.lt_of_not_le fun hle ↦ B.back _ (by rw [Nat.min_eq_right hle]; exact hn) he
    have h1 := h.1
    rw [Nat.min_eq_left (Nat.le_of_lt hj), Nat.min_eq_left hj] at h1
    exact h.2 ⟨j, hj, h1⟩
  have L2 := startHost_second L B hA hno
  have hR : @HrkCallsWith (K.second (· ∈ A) no why) c.rt (CallBack fun j ↦ r (i + min j n)) (fun _ _ _ _ ↦ True) c.rt.budget e V := by
    obtain ⟨r0, r1, r2, r3, r4⟩ := B.random
    exact @HrkCallsWith.mk (K.second (· ∈ A) no why) _ _ _ _ _ _ (fun σ m hm ↦ run_second (r0 σ m hm)) (fun σ m hm ↦ callBack_of (r1 σ m hm) hn) (fun σ m hm ↦ callBack_of (r2 σ m hm) hn) (fun σ m hm ↦ callBack_of (r3 σ m hm) hn)
      fun σ m hm ↦ callBack_of (r4 σ m hm) hn
  have hi0 : r (i + min 0 n) = r i := by rw [Nat.zero_min, Nat.add_zero]
  have hRP := @StartHost.random (K.second (· ∈ A) no why) _ _ _ L2
  have hpre0 : @StartPreK (K.second (· ∈ A) no why) c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap (r (i + min 0 n)).data := by
    rw [hi0]
    exact startPre_second hA hpre
  have hmask0 : PathMaskAt (r (i + min 0 n)).data.dmem := by rwa [hi0]
  obtain ⟨p, -, hp⟩ := @start_comes (K.second (· ∈ A) no why) c L2 hroom (fun j ↦ r (i + min j n)) hu2 (by show (r (i + min 0 n)).data.fsBase = K.tp; rw [hr.base]; exact hbase) 0 (by rw [second_labels]; show (r (i + min 0 n)).pc = _; rw [hi0]; exact hpc)
    (by rw [second_labels]; exact hpre0) (by rw [second_labels]; exact hmask0)
    (fun p ↦ ∃ h m, h ≤ p ∧ @EntropyAt (K.second (· ∈ A) no why) (fun j ↦ r (i + min j n)) h V e m p)
    (@leafLater_back (K.second (· ∈ A) no why) V c.rt c.rt.budget e _ 0 _ hRP hR hu2 (by show (r (i + min 0 n)).data.fsBase = K.tp; rw [hr.base]; exact hbase) (fun h p m _ h1 h2 ↦ .inr (.inr ⟨h, m, h1, h2⟩))
      fun h m _ ⟨_, _, _, _, _, again⟩ ↦ False.elim (by
        -- the execution stands still from `n` on, so a request after `n` has no return
        obtain ⟨a, h1, -, l, c1, c2, b, h2, -, -, h3, h4, h5, -⟩ := again n
        have h3 : r (i + min a n) = _ := h3
        have h4 : r (i + min b n) = _ := h4
        rw [Nat.min_eq_right h1] at h3
        rw [Nat.min_eq_right (by omega), h3] at h4
        have h6 := congrArg (fun s : MachineState ↦ rspOf s.data) h4
        simp only at h6
        rw [← h6] at h5
        bv_omega))
  -- an address of `A` is first met at `i + n`
  have at_n : (r (i + min p n)).pc ∈ A → min p n = n := fun h ↦ Nat.le_antisymm (Nat.min_le_right _ _) (Nat.le_of_not_lt fun hl ↦ hmin _ hl h)
  have cause : why → ProverAsm.Statement.Closed.NoMemory r i (i + n) := fun ⟨a, ha, h1, h2, h3⟩ ↦ ⟨i + a, i + (a + 1), by omega, by omega, by omega, h1, ⟨h2, fun _ _ _ ↦ by omega⟩, h3⟩
  refine ⟨i + min p n, Nat.le_add_right _ _, ?_⟩
  rcases hp with ⟨h1, h2⟩ | h1 | ⟨h, m, h1, h2⟩
  · have h1 : BackFrom (r (i + min 0 n)).data (r (i + min p n)) := h1
    have h2 : @StartPostK (K.second (· ∈ A) no why) _ _ _ _ _ _ _ (r (i + min 0 n)).data (r (i + min p n)).data := h2
    rw [hi0] at h1 h2
    have en := at_n (h1.1 ▸ hret)
    refine .inl ⟨h1, startPost_second href (by rwa [second_labels] at h2), fun hs ↦ by rw [en]; exact cause (@status_refuses (K.second (· ∈ A) no why) _ _ _ _ _ _ _ _ hv h2 hs)⟩
  · obtain ⟨⟨l, hl, h1⟩, h2, h3⟩ := h1
    rw [second_labels] at h1 h2
    have h1 : (r (i + min p n)).pc = _ := h1
    have en := at_n (h1 ▸ hfail l hl)
    exact .inr (.inl ⟨⟨⟨l, hl, h1⟩, h2, href⟩, by rw [en]; exact cause h3⟩)
  · exact .inr (.inr (.refused ⟨Nat.le_add_right _ _, by omega⟩ (entropy_second hA (fun _ ↦ rfl) hn h2)))

end

/-- **`start` from its call, in one execution, with the cause of a failure**, from what `start` needs of the host and of the state. `hA`: its code is at no address where the call ends. -/
theorem start_cause_at [Host] {c : Call} (L : StartHost c.rt c.rt.budget c.tb) (hroom : c.rt.budget + 10608 + Start.fsz ≤ c.S) (hv : ValidInput c.x) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hL : HrkCallsOn r c.rt c.rt.budget e V) {i : Nat} (hpc : (r i).pc = Kraken.label! startLabel) (hpre : StartPreK c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x c.R c.buf c.cap (r i).data) (hmask : PathMaskAt (r i).data.dmem)
    (hA : Clear startBodies (startExits (r i))) (B : LibraryBeside c.rt c.rt.budget c.tb (startExits (r i)) r V e) : ∃ j, i ≤ j ∧ StartCaused c r (RandomBytesEnd r V e i) i j := by
  have hfail : ∀ l ∈ allocFailureEntries, Kraken.label! l ∈ startExits (r i) := fun l hl ↦ List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  obtain ⟨j, hj, hE⟩ := start_comes_random L hroom hr hbase hL hpc hpre hmask
  by_cases hq : ∃ n, (r (i + n)).pc ∈ startExits (r i)
  swap
  · -- the call never ends there
    refine ⟨j, hj, ?_⟩
    have off : (r j).pc ∉ startExits (r i) := fun ha ↦ hq ⟨j - i, by rwa [show i + (j - i) = j by omega]⟩
    rcases hE with h1 | ⟨⟨l, hl, h1⟩, -⟩ | h1
    · exact absurd (h1.1.1 ▸ List.mem_cons_self) off
    · exact absurd (h1 ▸ hfail l hl) off
    · exact .inr (.inr h1)
  by_cases href : Host.refuses
  · obtain ⟨n, hn, hmin⟩ := first_place (Bad := (· ∈ startExits (r i))) (t := fun n ↦ r (i + n)) hq
    exact start_caused hv L hroom hr hbase hpc hpre hmask hA List.mem_cons_self hfail B href hn hmin
  · -- a host that refuses nothing
    refine ⟨j, hj, ?_⟩
    rcases hE with ⟨h1, h2⟩ | h1 | h1
    · exact .inl ⟨h1, h2, fun hs ↦ absurd (status_refuses hv h2 hs) href⟩
    · exact absurd h1.2.2 href
    · exact .inr (.inr h1)

/-- **`start` at its call in the entry, in one execution, with the cause of a failure.** -/
theorem start_cause [Host] {c : Call} {k : Nat} (hl : AllPlaced) (hk : Placed Prove.LeanvmProverExecute.code k) (hs : LabelsAlone stopLabels) (hc : c.Legal) {r : Nat → MachineState} {V : Seen} {e : BitVec 64} (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp)
    (hL : HrkCallsOn r c.rt c.rt.budget e V) {i : Nat} (h : AtStart c k (r i)) (B : LibraryBeside c.rt c.rt.budget c.tb (startExits (r i)) r V e) : ∃ j, i ≤ j ∧ StartCaused c r (RandomBytesEnd r V e i) i j :=
  start_cause_at (hc.startHost hl) hc.startRoom hc.valid hr hbase hL h.pc h.pre h.mask (start_clear hs hk h.frame.ret) B

/-- **Where each request of the call was granted, no allocation has failed and no status stands in the slot**: `start` returns with a program, or the random bytes do not come. The library can refuse other requests. -/
theorem StartCaused.granted [Host] {c : Call} {r : Nat → MachineState} {G : Nat → Prop} {i : Nat} (h : ∃ j, i ≤ j ∧ StartCaused c r G i j) (hno : ∀ j, ¬ ProverAsm.Statement.Closed.NoMemory r i j) :
    ∃ j, i ≤ j ∧ ((BackFrom (r i).data (r j) ∧ StartPostK shimRepr c.rt c.S (InRegions (startWrites c.tb)) c.tb c.σ c.x (r i).data (r j).data ∧ fieldOf (r j).data.dmem (reg (r i).data .rdi) 0 ≠ 2 ^ 64 - 1) ∨ G j) := by
  obtain ⟨j, hj, h | h | h⟩ := h
  · exact ⟨j, hj, .inl ⟨h.1, h.2.1, fun hs ↦ hno j (h.2.2 hs)⟩⟩
  · exact absurd h.2 (hno j)
  · exact ⟨j, hj, .inr h⟩

end ProverX64V3Clmul.Shim.ExecuteJoin

#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_caused
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.start_cause
#guard_axioms ProverX64V3Clmul.Shim.ExecuteJoin.StartCaused.granted
