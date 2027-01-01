module

public import ProverAsm.Bus.X64.Balance.Quiet
public import ProverAsm.Runtime.DispatchRt

/-!
# `leaf::prove_balance`: the pool after the part that does not touch it

- `pool_quiet`: at a cut over the outer memory `Quiet`, the pool is as ready for a dispatch as at the entry, with the
  same lines in the workers' scratches. The cut's frame gives it: no byte that a dispatch reads is the runtime's, on the
  stack, or in the regions that the function writes (`BalancePool`).
- `quiet_widen`: the cut is then one over `Out`, the outer memory of the code that dispatches.
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64

@[expose] public section

/-- **What `Quiet` holds is outer memory of the code that dispatches**, on any pool. -/
theorem quiet_out [Kraken.Labels] {σ0 : RtState} {S T : Nat} {pool wp : BitVec 64} {sc : Scratches} {a : BalanceArgs}
    {m0 : MachineData} {p : BitVec 64} (h : Quiet σ0 S a m0 p) : Out σ0 S pool wp T sc a m0 p := by
  rcases h with h | h | ⟨h | h, hn⟩
  · exact .inl h
  · exact .inr (.inl h)
  · refine .inr (.inr ⟨.inl ?_, hn⟩)
    rcases h with h | h | h | (⟨h2, -⟩ | ⟨h2, -⟩) | (⟨i, hi, -⟩ | h | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact absurd h2 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd hi (Nat.not_lt_zero _)
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  · exact .inr (.inr ⟨.inr h, hn⟩)

section
variable [Host] {k : Nat} {rt : Runtime} {S T : Nat} {σ0 : RtState} {pool wp cell : BitVec 64} {sc : Scratches}
  {a : BalanceArgs} {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st : MachineState}

/-- **The pool at a cut of the part that does not touch it**: ready for a dispatch, the scratches' lines the entry's.
The cut's dirty ranges lie in the frame, the result or a born region; the runtime there is at `σ`, the entry's live
blocks are still live and the new ones lie in memory that was not in use. -/
theorem pool_quiet (h : BalanceEntry rt S σ0 a m0) (hp : BalancePool S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF)
    (hd : ∀ q ∈ c.dirty, (q.1 = 0 ∧ q.2.2 ≤ fsz + 72) ∨ (q.1 = 1 ∧ q.2.2 ≤ 120) ∨
      (q.1 ∈ c.born ∧ ∃ j n, c.rs[q.1]? = some (j, n) ∧ q.2.2 ≤ n)) {σ : RtState}
    (hrt : RtAt rt σ0 m0 σ st.data) (hlive : ∀ b ∈ σ0.live, b ∈ σ.live) (hnew : LiveNew σ0 m0 σ) :
    PoolReady σ T pool wp cell sc st.data.dmem := by
  refine PoolReady.of_agree_lines hp.ready hrt.threads hrt.2.1.1 (fun i hi q hq => ?_) (fun q hq hm => ?_)
    (fun _ _ _ hb => hlive _ hb) (fun b hb _ => hlive b hb) (fun q _ ho => hrt.2.2 q ho) (fun b hb => ?_) fun q hq => ?_
  · obtain ⟨hm, ho⟩ := PoolReady.tlsByte hp.ready hi (.inr hq)
    exact hA.kept.getRt ho hm
  · -- a byte that a dispatch reads is as at the entry
    have key : ¬scratchRet m0 S q ∧ ¬σ0.own q ∧ ¬InRegions (preRs m0 a) q := by
      rcases hq with hq | ⟨i, hi, hq⟩
      · obtain ⟨h1, h2, -, h4⟩ := hp.shared.2.2.2.1 q (.inl hq)
        exact ⟨h1, h2, fun ⟨r, hr, hx⟩ => h4 ⟨r, List.mem_append_right _ hr, hx⟩⟩
      · have hin : InRegions (sc.regions T) q :=
          ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
        exact ⟨hp.offStack q hin, (PoolReady.tlsByte hp.ready hi (.inl hq)).2, hp.scratch q hin⟩
    obtain ⟨h1, h2, h3⟩ := key
    refine byte_kept h hS hA hrs hl hd (fun ⟨r, hr, hx⟩ => h3 ⟨r, ?_, hx⟩) h2 h1
      (not_out_of h2 (fun ⟨r, hr, hx⟩ => h3 ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hx⟩) h1 hm) hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · refine (Classical.em (b ∈ σ0.live)).imp id fun h0 i hi q hq hx => ?_
    obtain ⟨hm, ho⟩ := PoolReady.tlsByte hp.ready hi hq
    rcases hnew b hb h0 q hx with h1 | h1
    · exact ho h1
    · unfold Unm at h1; rw [Option.isNone_iff_eq_none.mp h1] at hm; cases hm
  · -- a worker's `WORKER_ID` word is as at the entry
    obtain ⟨i, -, hi, hq'⟩ := hq
    obtain ⟨h1, h2, -, h4⟩ := hp.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hq'⟩))
    have h3 : ¬InRegions (preRs m0 a) q := fun ⟨r, hr, hx⟩ => h4 ⟨r, List.mem_append_right _ hr, hx⟩
    have hm := (PoolReady.tlsByte hp.ready hi (.inr (.inl hq'))).1
    refine byte_kept h hS hA hrs hl hd (fun ⟨r, hr, hx⟩ => h3 ⟨r, ?_, hx⟩) h2 h1
      (not_out_of h2 (fun ⟨r, hr, hx⟩ => h3 ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr), hx⟩) h1 hm) hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self

/-- **A cut over `Quiet` is one over `Out`**, when its regions begin with the start's and each other one is born. -/
theorem quiet_widen (h : BalanceEntry rt S σ0 a m0) (hS : fsz ≤ S)
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) {rest : List (Nat × Nat)}
    (hrs : c.rs = rsF ++ rest) (hl : c.labels = labsF) (hb : ∀ r < c.rs.length, 7 ≤ r → r ∈ c.born) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c P g st (rtRel σ0.own) :=
  { hA with
    frame := hA.frame.mono fun _ hx => hx.imp_right (Or.imp_right (Or.imp_left quiet_out))
    outer := fun r b n hr hnb i hi => by
      have hr7 : r < 7 := by
        by_contra h7
        exact hnb (hb r (regions_lt hr) (by omega))
      rw [regions_rsF hA hrs hl hr7] at hr
      exact (((start_facts h hS).1 _ (List.mem_of_getElem? hr)).2.2 i hi).2 _ _ _ _
    born := fun r hr b n hb i hi => (hA.born r hr b n hb i hi).imp_left quiet_out }

end

end

end ProverAsm.Bus.X64.Balance
