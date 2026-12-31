module

public import ProverAsm.Runtime.X64.Topology.Stat.OpenAny
public import ProverAsm.Runtime.X64.Topology.Stat.Io
public import ProverAsm.Heavy

/-!
# `File::open_c` meets the file functions' contract

`Hrk/Open.lean` proves the function for `getrandom::DEVICE`, with the path a parameter. The file functions open their
files with the same options, so `open_c_spec` is that proof with `IoOk`'s entry and `Eff`'s return.
-/

namespace ProverAsm.Runtime.Topo.Stat.OpenC

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le

public section

/-- The options' fields, from their words. -/
theorem opt_words {d : DataMem} {a : BitVec 64} (h : ReadOpts d a) :
    ∀ q ∈ OpenAny.optWords, WordAt d (a + BitVec.ofNat 64 q.1) q.2.1 q.2.2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have z : ∀ i, 9 ≤ i → i < 14 → WordAt d (a + BitVec.ofNat 64 i) 1 0 := fun i h4 h5 ↦
    word1 (x := 0#64) (by decide) (h3 i h4 h5)
  intro q hq
  simp only [OpenAny.optWords, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have hi : i < 4 := hi
    rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _, h1.byte (by omega)]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, h => omega
  · refine wordAt_of_digits (by decide) fun i hi ↦ ?_
    have hi : i < 4 := hi
    rw [addr_add, h1.byte (by omega)]
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ => rfl
    | _ + 4, h => omega
  · exact h2
  all_goals exact z _ (by decide) (by decide)

/-- No region that `hashmap_random_keys` reads is empty. -/
theorem reads_pos [Kraken.Labels] : ∀ r ∈ hrkReads, 0 < r.2 := fun r hr ↦ by
  simp only [hrkReads, hrkLibcSyms, hrkImageReads, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Nat.zero_lt_succ _

section
variable [Host] {rt : Runtime} {R : Retries rt} {S S0 k ki : Nat} {tb e : BitVec 64}

/-- **`File::open_c` meets its contract**, with 80 bytes of stack besides its calls' `S0`. An interrupted `open64` is
called again, as often as `R` allows (`Hrk/Contract.lean`). -/
theorem open_c_spec (hp : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.FileOpenC.code k)
    (hi : NativeRustcX64.Placed ProverX64V3Clmul.Runtime.IsInterrupted.code ki) (hL : IoLibc R S0 e) (hS : 80 + S0 ≤ S) :
    OpenCSpec rt S tb := by
  rintro σ m0 ⟨h1, h2, ⟨o1, o2, o3, o4⟩, n, h4, h5, h6⟩
  rw [show Kraken.label! openCLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  have hb : Base rt S σ m0 := Base.of_pre ⟨h1.1.1.1, h1.1.1.2.1, io_rnd h1, fun r hr ↦ (h1.2.1.2.2.2.2.1 r hr).1⟩
  have off : ∀ {a : BitVec 64} {n : Nat}, CallerBytes σ S m0 a n → OffNamed tb a n → OpenAny.Off S σ m0 a n :=
    fun hc hn ↦ ⟨hc.1, hc.2.1, fun i hi ↦ ⟨(hc.2.2 i hi).1, (hc.2.2 i hi).2, fun ⟨r, hr, hp⟩ ↦
      hn i hi (.inr (.inl ⟨r, List.mem_append_left _ hr, hp⟩))⟩⟩
  have hpre : OpenAny.Pre rt S σ m0 :=
    { base := hb
      res := off h2.1.1 h2.2
      resGot := h2.1.2
      resReads := fun r hr ↦ apart_of_off (Nat.zero_lt_succ _) (reads_pos r hr) h2.1.1.2.1
        (hb.reg r (List.mem_append_right _ hr)).1 fun i hi hp ↦
          h2.2 i hi (.inr (.inl ⟨r, List.mem_append_right _ hr, hp⟩))
      opt := off o1 o2
      resOpt := o3
      opts := opt_words o4
      path := ⟨n, off h4 h5, h6⟩ }
  refine (OpenAny.open_ok (st := ⟨m0, Host.addrOf (k + 0)⟩) hS hp hi hL rfl hpre).mono
    fun st ⟨g1, g2, ⟨σ', hr⟩, g4, g5, g6⟩ ↦ .inl ⟨g1, g2, σ', ⟨⟨⟨g4, hr.keptOff.mono fun _ h ↦ .inl h⟩, hr.inv, hr.live, fun p hp ↦ ?_,
      fun p hp ↦ (hr.gift p hp).imp id .inl, hr.got, hr.thr⟩, fun p hp ↦ (hr.gift p hp).imp id .inl, fun L hL ↦ ⟨[], ?_⟩,
      fun _ hb ↦ (nomatch hb), hr.hole, g5, fun _ h ↦ .inl (hr.liveEq ▸ h)⟩, ?_⟩
  · refine hr.same p fun h ↦ hp ?_
    rcases h with h | ((h | h) | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl (.inl (.inr h))))
    · exact .inr (.inr (.inl (.inl (.inl h))))
    · exact .inr (.inr (.inr h))
  · rw [hr.liveEq]
    exact hL
  · refine g6.imp id fun ⟨w1, v, hv, w2⟩ ↦ ⟨w1, v, ?_, w2⟩
    unfold IoErrOk
    omega

#guard_axioms open_c_spec

end

end

end ProverAsm.Runtime.Topo.Stat.OpenC
