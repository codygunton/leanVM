import ProverX64V3Clmul.Shim.ExecuteJoin.StartCause
import ProverX64V3Clmul.Runtime.LibraryAnswers
import ProverAsm.Heavy

/-!
# `start` comes to its return address for the first time with its return (x86-64)

**`start_first`**: the first clause of P.06 in one execution, and no place before the end is at the return address. Beside the premises of the plain clause:

- the return address is in none of the functions that `start` runs (`Clear startBodies`), and no entry of the library;
- the library answers (`LibraryAnswers`), and its calls for random bytes pass no address of the return (`RandomOff`).

If the execution is never at the return address, this is `start_from`. Otherwise the execution that stays at its first place there is one of the host with data at that address, and `start_from` is used at that host.
-/

namespace Frozen.P06

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Runtime.Hrk (CallSpec EntropyAt EntropyEndless HrkCallsOn HrkCallsWith PathMaskAt Seen)
open ProverAsm.Runtime.Cause
open ProverX64V3Clmul
open ProverX64V3Clmul.DispKit (BackFrom CallOff LibraryAnswers Trace first_place haltAt haltAt_first)
open ProverX64V3Clmul.Shim.StartK
open ProverX64V3Clmul.Shim.ExecuteJoin
open Frozen.P08 (Clear exitHost)

/-- **The library's calls for random bytes in the execution `r`**: a call that returns has its contract, and up to its return `r` is at no address of `A`. -/
abbrev RandomOff [Host] (A : List Int64) (r : Nat → MachineState) (rt : Runtime) (S : Nat) (e : BitVec 64) (V : Seen) : Prop := @HrkCallsWith (exitHost A) rt (CallOff (· ∈ A) r) (fun _ _ _ _ ↦ True) S e V

section
variable [K : Host] {A : List Int64} {rt : Runtime} {S0 startStack : Nat} {tls : BitVec 64}

/-- What `start` needs of the host with data at `A`. -/
private theorem startHost_exit (L : StartHost rt S0 tls) (hL : LibraryAnswers rt S0 tls) (hp : @PltJmp (exitHost A) "__tls_get_addr") (hA : Clear startBodies A) : @StartHost (K.second (· ∈ A) (fun _ _ ↦ False) Host.refuses) rt S0 tls := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, -, h11, -⟩ := hL.mask (B := (· ∈ A))
  refine startHost_same L second_labels (fun i F hi h ↦ h.imp fun k hp ↦ second_placed hp fun j hj hz hc ↦ hA F (List.mem_of_getElem? hi) k hp _ hc ⟨j, hj, hz, rfl⟩) ?_ (fun σ m hm ↦ run_second (h11 σ m hm)) (fun m hm ↦ run_second (hp m hm))
  rintro ⟨kO, hO⟩
  exact @MemLibc.mk (K.second (· ∈ A) (fun _ _ ↦ False) Host.refuses) _ _ (fun m hm ↦ run_second (h1 m hm)) (fun m hm ↦ run_second (h2 m hm)) (fun m hm ↦ run_second (h3 m hm)) (fun σ m hm ↦ run_second (h5 σ m hm)) (fun σ m hm ↦ run_second (h6 σ m hm))
    (fun σ n m hm ↦ run_second (h7 σ n m hm)) (fun σ m hm ↦ run_second (h8 σ m hm)) (fun σ n m hm ↦ run_second (h9 σ n m hm)) fun _ ↦ letI := K.second (· ∈ A) (fun _ _ ↦ False) Host.refuses; ProverAsm.Runtime.OnceWalk.onceCall_spec hO

/-- **The first clause of P.06**, with the first arrival. -/
theorem start_first {k i : Nat} (L : StartHost rt S0 tls) (hL : LibraryAnswers rt S0 tls) (hS : S0 + 10608 + Shim.Start.fsz ≤ startStack) {r : Nat → MachineState} {V : Seen} {e buf : BitVec 64} {cap : Nat} {σ : RtState} {x : ProverAsm.Statement.Input}
    {R SM : BitVec 64 → Prop} {m : MachineData} (hk : Placed Prove.LeanvmProverPinStart.code k) (hr : Trace r) (hbase : (r 0).data.fsBase = Host.tp) (hrand : HrkCallsOn r rt S0 e V) (hoff : RandomOff [retOf m] r rt S0 e V)
    (hplt : @PltJmp (exitHost [retOf m]) "__tls_get_addr") (hA : Clear startBodies [retOf m]) (hlib : ¬ Host.library.entry (retOf m)) (hi : r i = ⟨m, Host.addrOf k⟩) (hpre : StartPreK rt startStack SM tls σ x R buf cap m) (hmask : PathMaskAt m.dmem) :
    ∃ j, i ≤ j ∧ (∀ l, i ≤ l → l < j → (r l).pc ≠ retOf m) ∧ ((r j).pc = retOf m ∧ rspOf (r j).data = rspOf m + 8#64 ∧ StartPostK shimRepr rt startStack SM tls σ x m (r j).data ∨
      ProverX64V3Clmul.Runtime.AllocAbort (r j) ∨ RandomBytesEnd r V e i j) := by
  by_cases hq : ∃ n, (r (i + n)).pc ∈ [retOf m]
  swap
  · obtain ⟨j, h1, h2⟩ := start_from L.callees L.random L.memory L.tls L.plt L.tables hS hk hr hbase hi hpre hmask (random_ends L.random hr hbase hrand)
    exact ⟨j, h1, fun l hl _ he ↦ hq ⟨l - i, by rw [show i + (l - i) = l by omega, he]; exact .head _⟩, h2⟩
  obtain ⟨n, hn, hmin⟩ := first_place (Bad := (· ∈ [retOf m])) (t := fun n ↦ r (i + n)) hq
  have ht : Trace fun j ↦ r (i + j) := fun j ↦ hr (i + j)
  have hh : haltAt (· ∈ [retOf m]) (fun j ↦ r (i + j)) = fun j ↦ r (i + min j n) := haltAt_first (Bad := (· ∈ [retOf m])) (t := fun j ↦ r (i + j)) hn hmin
  have hu1 : @Trace (exitHost [retOf m]) fun j ↦ r (i + min j n) := hh ▸ ht.haltAt fun a ha ↦ List.mem_singleton.1 ha ▸ hlib
  have hu2 : @Trace (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) fun j ↦ r (i + min j n) := hu1.second fun _ _ h ↦ h
  have L2 := startHost_exit L hL hplt hA
  have hR : @HrkCallsWith (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) rt (ProverX64V3Clmul.Shim.StartK.CallBack fun j ↦ r (i + min j n)) (fun _ _ _ _ ↦ True) S0 e V := by
    obtain ⟨r0, r1, r2, r3, r4⟩ := hoff
    exact @HrkCallsWith.mk (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) _ _ _ _ _ _ (fun σ m hm ↦ run_second (r0 σ m hm)) (fun σ m hm ↦ callBack_of (r1 σ m hm) hn) (fun σ m hm ↦ callBack_of (r2 σ m hm) hn) (fun σ m hm ↦ callBack_of (r3 σ m hm) hn)
      fun σ m hm ↦ callBack_of (r4 σ m hm) hn
  have hi0 : r (i + min 0 n) = r i := by rw [Nat.zero_min, Nat.add_zero]
  have hbase0 : (r (i + min 0 n)).data.fsBase = K.tp := by rw [hr.base]; exact hbase
  have hk2 : @Placed (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) Prove.LeanvmProverPinStart.code k := second_placed hk fun j hj hz hc ↦ hA _ (.head _) k hk _ hc ⟨j, hj, hz, rfl⟩
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := L2
  obtain ⟨p, -, hp⟩ := @start_from (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) rt startStack tls S0 k 0 l2 l3 l4 l5 l6 l7 hS (fun j ↦ r (i + min j n)) buf cap σ x R SM m hk2 hu2 hbase0
    (by show r (i + min 0 n) = _; rw [hi0, hi, second_addrOf]) (startPre_second hA hpre) (by rw [second_labels]; exact hmask)
    (fun p ↦ ∃ h m', h ≤ p ∧ @EntropyAt (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) (fun j ↦ r (i + min j n)) h V e m' p)
    (@leafLater_back (K.second (· ∈ [retOf m]) (fun _ _ ↦ False) Host.refuses) V rt S0 e _ 0 _ l3 hR hu2 hbase0 (fun h p m' _ h1 h2 ↦ .inr (.inr ⟨h, m', h1, h2⟩))
      fun h m' _ ⟨_, _, _, _, _, again⟩ ↦ False.elim (by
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
  refine ⟨i + min p n, Nat.le_add_right _ _, fun l h1 h2 he ↦ hmin (l - i) (by omega) (by show (r (i + (l - i))).pc ∈ _; rw [show i + (l - i) = l by omega, he]; exact .head _), ?_⟩
  rcases hp with ⟨h1, h2, σ', g1, g2, g3, g4, g5, g6⟩ | ⟨⟨l, hl, h1⟩, h2, h3⟩ | ⟨h, m', h1, h2⟩
  · rw [second_labels] at g1 g5
    exact .inl ⟨h1, h2, σ', g1, g2, g3, g4, g5, g6⟩
  · rw [second_labels] at h1 h2
    exact .inr (.inl ⟨⟨l, hl, h1⟩, h2, h3⟩)
  · exact .inr (.inr (.refused ⟨Nat.le_add_right _ _, by omega⟩ (entropy_second hA (fun _ ↦ rfl) hn h2)))

end

end Frozen.P06

#guard_axioms Frozen.P06.start_first
