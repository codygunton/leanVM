module

public import ProverAsm.Runtime.X64.Hrk.EntropyAt
public import ProverAsm.Runtime.X64.Topology.Premises
public import ProverAsm.Runtime.X64.Topology.Out
import ProverX64V3Clmul.Runtime.TraceBack
import ProverAsm.Heavy

/-!
# The hash keys' draw, as `TOPOLOGY`'s setup calls it (x86-64)

`RandomKeysSpec`: `hashmap_random_keys` returns, or is at one of the setup's ends. `randomKeys_spec`: from the pinned code and the C
library's functions, in each execution (`HrkCallsOn`). A request without an answer is one end (`TopologyInitEnd.request`). Its two stops are `panic_fmt`, for an error of `getrandom` that std neither repeats nor answers by
`/dev/urandom`, and `Result::unwrap_failed`, for a device that does not supply the bytes.
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverX64V3Clmul.DispKit (Trace BackFrom eventually_of_all_traces)

/-- **`hashmap_random_keys`**, with its statics `HrkStatics` and `RandomInit`: memory changed only in the runtime's memory, the scratch
stack and `hrkWrites`; the statics valid for the next call; the runtime given nothing, its live blocks and the hole as before. -/
@[expose] public def RandomKeysSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, TopoOrOut (Kraken.label! hashmapRandomKeysLabel)
    (fun m ↦ RtPre rt S σ m ∧ m.df = false ∧ HrkStatics S σ m ∧ RandomInit S σ m)
    (fun m m' ↦ (∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ hrkWrites, InRange r.1 r.2 p) m m' ∧
      NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m m' ∧ RandomStatics m'.dmem) ∧ m'.df = false)

/-- One of finitely many cases holds again and again. -/
theorem often_one {α : Type} {Q : α → Nat → Prop} (L : List α) (h : ∀ N, ∃ i, N ≤ i ∧ ∃ x ∈ L, Q x i) : ∃ x ∈ L, ∀ N, ∃ i, N ≤ i ∧ Q x i := by
  induction L with
  | nil => obtain ⟨_, _, _, h, _⟩ := h 0; exact nomatch h
  | cons a L ih =>
    by_cases ha : ∀ N, ∃ i, N ≤ i ∧ Q a i
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨N0, hN⟩ := Classical.not_forall.mp ha
      obtain ⟨x, hx, h'⟩ := ih fun N ↦ by
        obtain ⟨i, h1, x, hx, h2⟩ := h (max N N0)
        rcases List.mem_cons.mp hx with rfl | hx
        · exact absurd ⟨i, by omega, h2⟩ hN
        · exact ⟨i, by omega, x, hx, h2⟩
      exact ⟨x, List.mem_cons_of_mem _ hx, h'⟩

/-- **From the pinned code**, with contracts that say of a request only what holds if it returns, in each execution. -/
public theorem randomKeys_spec [Host] {V : Seen} {rt : Runtime} {S S0 : Nat} {e : BitVec 64} {k kn kd ko ki kc : Nat}
    (hS : 832 + S0 ≤ S) (hp : NativeRustcX64.Placed ProverX64V3Clmul.Isa.LinuxHashmapRandomKeys.code k)
    (hpn : NativeRustcX64.Placed ProverX64V3Clmul.Isa.ErrorError.code kn)
    (hpd : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.DeviceInit.code kd)
    (hpo : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code ko)
    (hpi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki)
    (hpc : NativeRustcX64.Placed ProverX64V3Clmul.Isa.OnceCall.code kc) (hL : ∀ t, Trace t → (t 0).data.fsBase = Host.tp → HrkCallsOn t rt S0 e V) : RandomKeysSpec rt S := by
  intro σ m ⟨h1, h2, h3, h4⟩
  refine Eventually.ofThread fun hb ↦ eventually_of_all_traces fun t ht h0 ↦ ?_
  have hbase : (t 0).data.fsBase = Host.tp := by rw [h0]; exact hb
  have req : ∀ {kh ko' : Nat} {l : Label} {a : Int64}, LeafSite kh ko' l a → l ∈ topoRequests := fun h ↦ by
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  suffices h : ∃ k, 0 ≤ k ∧ ∃ j, ((t j).pc = retOf m ∧ rspOf (t j).data = rspOf m + 8#64 ∧ ((∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ hrkWrites, InRange r.1 r.2 p) m (t j).data ∧
      NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m (t j).data ∧ RandomStatics (t j).data.dmem) ∧ (t j).data.df = false)) ∨ TopoOut (t j) from let ⟨_, _, h⟩ := h; h
  refine hashmap_random_keys_sites (p := 0)
    (G := fun _ ↦ ∃ j, ((t j).pc = retOf m ∧ rspOf (t j).data = rspOf m + 8#64 ∧ ((∃ σ', RtPost rt S σ σ' (fun p ↦ ∃ r ∈ hrkWrites, InRange r.1 r.2 p) m (t j).data ∧
      NoGift σ σ' m ∧ σ'.live = σ.live ∧ HoleKept m (t j).data ∧ RandomStatics (t j).data.dmem) ∧ (t j).data.df = false)) ∨ TopoOut (t j))
    hS hp hpn hpd hpo hpi hpc (hL t ht hbase) ht hbase ⟨h1, h2, h4, fun r hr ↦ (h3 r hr).1⟩
    (fun r g1 g2 ⟨g3, g4, _⟩ ↦ .done _ fun i _ hi ↦ ⟨i, Nat.le_refl _, i, by rw [hi]; exact .inl ⟨g1, g2, g3, g4⟩⟩)
    (fun i ⟨k', hp', h⟩ ↦ ⟨i, .inr (h.elim (fun h ↦ TopoOut.of_call .keysError hp' h trivial) fun h ↦ TopoOut.of_call .keysDevice hp' h trivial)⟩)
    (fun i _ ⟨kh, ko', _, _, _, h⟩ ↦ ?_) (fun _ i _ ⟨_, _, _, _, _, _, l, c, h0, h1, _, h2, h3⟩ ↦ ?_) 0 (Nat.le_refl _) h0
  · -- One request of the finitely many is asked for ever.
    obtain ⟨⟨⟨l, a⟩, s⟩, hx, h⟩ := often_one (Q := fun (x : (Label × Int64) × BitVec 64) i ↦ ∃ c r j, i < j ∧ retOf c = x.1.2 ∧ rspOf c = x.2 ∧ t i = ⟨c, Kraken.label! x.1.1⟩ ∧ t j = ⟨r, retOf c⟩ ∧
        rspOf r = rspOf c + 8#64 ∧ Asks e x.1.1 r ∧ x.1.1 ∈ topoRequests ∧ ErrnoFrom c e ∧ (x.1.1 = "syscall" → reg c .rdi = 318#64))
      (([("getrandom", Host.addrOf (kh + 33)), ("syscall", Host.addrOf (kh + 68)), ("read", Host.addrOf (kh + 142)), ("open64", Host.addrOf (ko' + 95))] : List (Label × Int64)).flatMap fun x ↦
        [(x, rspOf m - 112#64), (x, rspOf m - 112#64 - 640#64 - 80#64)]) fun N ↦ by
          obtain ⟨i, g1, _, l, c, r, j, ⟨⟨σ', g9⟩, g10⟩, g2, g3, g4, g5, g6, g7, g8⟩ := h N
          refine ⟨i, g1, ((l, retOf c), rspOf c), List.mem_flatMap.mpr ⟨(l, retOf c), ?_, ?_⟩, c, r, j, g2, rfl, rfl, g5, g6, g7, g8, req g3, errnoFrom (hL t ht hbase).errno g9, g10⟩
          · rcases g3 with ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ | ⟨rfl, g⟩ <;> rw [g] <;> simp
          · rcases g4 with g | g <;> rw [g] <;> simp
    obtain ⟨i0, -, c0, _, _, -, k1, k2, k3, -, -, -, hl, he, hs⟩ := h 0
    refine ⟨i0, .inr (.request ⟨l, hl, by rw [k3], fun h ↦ .inl (by rw [k3]; exact hs h), fun n ↦ t (i0 + n), fun n ↦ ht (i0 + n), rfl, .inr ⟨e, by rw [k3]; exact he, fun N ↦ ?_⟩⟩)⟩
    obtain ⟨i, g1, c, r, j, g2, g3, g4, -, g6, g7, g8, -, -⟩ := h (i0 + N)
    refine ⟨j - i0, by omega, ?_⟩
    show BackFrom (t i0).data (t (i0 + (j - i0))) ∧ Asks e l (t (i0 + (j - i0))).data
    rw [show i0 + (j - i0) = j by omega, g6, k3]
    exact ⟨⟨g3.trans k1.symm, by show rspOf r = rspOf c0 + 8#64; rw [g7, g4, k2]⟩, g8⟩
  · exact ⟨i, .inr (.request ⟨l, req h1, by rw [h2], fun h ↦ .inl (by rw [h2]; exact h0.2 h), fun n ↦ t (i + n), fun n ↦ ht (i + n), rfl, .inl fun j hj ↦ by rw [h2]; exact h3 (i + j) (by omega)⟩)⟩

#guard_axioms randomKeys_spec

end ProverAsm.Runtime.Topo
