module

public import ProverAsm.Whir.Open.Calls.DispSlots
public import ProverAsm.Whir.Open.Calls.DispLone
public import ProverAsm.Whir.Rec.Commit.Site58
public import ProverAsm.Whir.Rec.Kit.Entry
public import ProverAsm.Contract.Whir.RecCut
public import ProverX64V3Clmul.Whir.RecDrain.Contract
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Rec.Kit.Objects
import ProverAsm.Runtime.Fragment
import ProverAsm.Heavy
public meta import Bridge.ProverAsm.Statement.Whir.X64
public meta import ProverAsm.Whir.X64.RecDrain.Contract

/-!
# The out-of-domain value's sum: the job's bytes in the recursive prover's memory (x86-64)

- `prm58`: where the job finds its data: closures in the frame, the folded polynomial and the equality table in held blocks, a slot for each thread in the block `buf`.
- `SumWords`: the words and the rows, in a memory. `sumRo`: the read-only data that the job reads.
- `rec_in`, `rec_places`: the premises of the job's contract.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open ProverAsm.Statement.Whir.X64
open ProverAsm.Runtime.X64.DispSite
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Whir.X64.RecDrain (Prm OptEAt tlsA tabA tabLabel recDrainJob)
open ProverX64V3Clmul.Whir.RecDrain (RecIn RecPlaces rdB atCell)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- **Where the job finds its data.** -/
def prm58 (m0 : MachineData) (T : Nat) (cell buf pp ep : BitVec 64) (p eq : List E) : Prm :=
  ⟨T, fr m0 960, fr m0 3136, fr m0 1504, fr m0 400, fr m0 496, fr m0 2104, cell, buf, pp, ep, p, eq⟩

/-- **The job's words and rows** in the memory of `m`. -/
structure SumWords [Kraken.Labels] (m0 : MachineData) (T : Nat) (buf pp ep : BitVec 64) (p eq : List E) (m : MachineData) : Prop where
  w960 : FrWord m0 960 (fr m0 3136).toNat m
  w968 : FrWord m0 968 (fr m0 1504).toNat m
  w3136 : FrWord m0 3136 buf.toNat m
  w3144 : FrWord m0 3144 1 m
  w3152 : FrWord m0 3152 T m
  w1504 : FrWord m0 1504 (fr m0 400).toNat m
  w400 : FrWord m0 400 (fr m0 496).toNat m
  w408 : FrWord m0 408 (fr m0 2104).toNat m
  w504 : FrWord m0 504 pp.toNat m
  w512 : FrWord m0 512 p.length m
  w2112 : FrWord m0 2112 ep.toNat m
  w2120 : FrWord m0 2120 eq.length m
  rows : EsAt m.dmem pp p
  eqs : EsAt m.dmem ep eq

/-- The read-only data that the job reads: the `tls_index` of the worker's number, and a table. -/
def sumRo [Kraken.Labels] : List (BitVec 64 × Nat) := [(tlsA, 16), (tabA, 16)]

/-- **The job's bytes** in the frame, in held blocks and in read-only data. -/
def jb58 [Kraken.Labels] (P : Prm) (q : BitVec 64) : Prop := rdB P q ∨ InRange P.base (128 * P.T) q

/-- The regions of the frame that the job reads. -/
def sumFr : List (Nat × Nat) := [(960, 16), (3136, 24), (1504, 8), (400, 16), (504, 16), (2112, 16)]

end

public section

theorem rd_env {m0 : MachineData} {T : Nat} {cell buf pp ep : BitVec 64} {p eq : List E} : ProverX64V3Clmul.Whir.RecDrain.rdEnv (prm58 m0 T cell buf pp ep p eq) = sumFr.map fun x ↦ (fr m0 x.1, x.2) := by
  have e : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (fr_off (m0 := m0) o 8).symm
  simp only [ProverX64V3Clmul.Whir.RecDrain.rdEnv, prm58, sumFr, List.map_cons, List.map_nil, e]

theorem tab_mem : (tabLabel, ProverAsm.Whir.X64.FoldRows.shuffleA) ∈ recTables ++ calleeTables := by heavy_decide

/-- **The read-only data is in place.** -/
theorem sumRo_sub [Kraken.Labels] : ∀ r ∈ sumRo, r ∈ readOnly := by
  intro r hr
  simp only [sumRo, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))))
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, tab_mem, rfl⟩))

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 s : MachineData} {own1 : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {F' : Nat} {buf pp ep : BitVec 64} {p eq : List E}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- Two held regions of two blocks are apart. -/
theorem held_apart (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' ((buf, 128 * T) :: own1) m1) (hnew : (buf, 128 * T) ∉ own1) {q : BitVec 64} {n : Nat} (hq : Held own1 q n) (hw : NoWrap q n) (hn0 : 0 < n) (h0 : 0 < T) :
    Apart q n buf (128 * T) ∧ ∀ x, InRange q n x → InRegions own1 x := by
  obtain ⟨b, hb, rfl, hn⟩ := hq.resolve_left (Nat.ne_of_gt hn0)
  have hin : ∀ x, InRange b.1 n x → InRange b.1 b.2 x := fun x hx ↦ Nat.lt_of_lt_of_le hx hn
  refine ⟨Fragment.apart_of_disjoint hn0 (by omega) hw (own_live h List.mem_cons_self).2.1 fun x h1 h2 ↦ hnew ?_, fun x hx ↦ ⟨b, hb, hin x hx⟩⟩
  exact own_eq h (List.mem_cons_of_mem _ hb) List.mem_cons_self (hin x h1) h2 ▸ hb

/-- **The premises on the job's memory**, in a state `s` that the code reaches from the cut with writes to its frame and `IN_TASK` only. -/
theorem rec_in (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h16 : (tabA : BitVec 64).toNat % 16 = 0)
    (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' ((buf, 128 * T) :: own1) m1) (hnew : (buf, 128 * T) ∉ own1) (L : Lead m0 F' tb m1 s) (hF : F' ≤ S) (hFF : recFrame ≤ F') (h0 : 0 < T)
    (hal : buf.toNat % 128 = 0) (hw : SumWords m0 T buf pp ep p eq s) (hp : Held own1 pp (24 * p.length)) (he : Held own1 ep (24 * eq.length)) (hle : p.length ≤ eq.length) (hp0 : 0 < p.length)
    (hz : ∀ i < T, WordAt s.dmem (off buf (128 * i)) 8 0) : RecIn (prm58 m0 T cell buf pp ep p eq) s.dmem := by
  have H := home_of hE hI htb
  have R := (ro_of hE hI).sub sumRo_sub
  have hS : recFrame ≤ S := by omega
  have hrf : recFrame = 7816 := rfl
  have hr := H.rsp
  have hmem : (buf, 128 * T) ∈ (buf, 128 * T) :: own1 := List.mem_cons_self
  obtain ⟨bm, bw, -, blt, -, -⟩ := own_live h hmem
  have bw : buf.toNat + 128 * T ≤ 2 ^ 64 := bw
  -- A region of the frame.
  have fn : ∀ o, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun o ho ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS]
  have frg : ∀ o n, 0 < n → o + n + 48 ≤ recFrame → NoWrap (fr m0 o) n ∧ Apart (fr m0 o) n buf (128 * T) := fun o n hn ho ↦ by
    have hw : NoWrap (fr m0 o) n := by unfold NoWrap; rw [fn o (by omega)]; omega
    refine ⟨hw, Fragment.apart_of_disjoint hn (by omega) hw bw fun x h1 h2 ↦ h.own_stk H hmem h2 (H.stkR.mpr ?_)⟩
    rw [inRange_iff hw, fn o (by omega)] at h1
    omega
  -- The read-only bytes.
  have ro : ∀ q, InRegions sumRo q → s.dmem.get? q = m0.dmem.get? q ∧ (s.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨a1, a2, -, -, -, a6⟩ := R.now H h hq
    have := L.same q fun hx ↦ hx.elim (fun hx ↦ a6 (H.stkR.mpr (by unfold FrLow at hx; omega))) fun hx ↦ (R.free q hq).2.2.2 hx
    exact ⟨this.trans a1, by rw [this]; exact a2⟩
  have roT : ∀ i < 16, InRegions sumRo (tlsA + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, List.mem_cons_self, inRange_lt' hi⟩
  have roB : ∀ i < 16, InRegions sumRo (tabA + BitVec.ofNat 64 i) := fun i hi ↦ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, inRange_lt' hi⟩
  have roA : ∀ r ∈ sumRo, NoWrap r.1 r.2 → 0 < r.2 → Apart r.1 r.2 buf (128 * T) := fun r hr hw hn ↦ Fragment.apart_of_disjoint hn (by omega) hw bw fun x h1 h2 ↦ by
    obtain ⟨-, a2, a3, a4, -, a6⟩ := R.now H h ⟨r, hr, h1⟩
    obtain ⟨b1, b2, -⟩ := R.free x ⟨r, hr, h1⟩
    rcases h.own_src hmem h2 with (hz | hz | ⟨i, hi, hz⟩) | ⟨b, hb, hz⟩
    · exact b1 hz
    · rw [← (R.now H h ⟨r, hr, h1⟩).1] at hz
      exact not_none_of_some a2 hz
    · obtain ⟨b, hb, hz⟩ := line_region hi hz
      exact b2 ⟨b, List.mem_append_left _ hb, hz⟩
    · exact b2 ⟨b, List.mem_append_right _ (List.mem_cons_of_mem _ hb), hz⟩
  obtain ⟨t1, t2, t3⟩ : TlsIndexAt m0.dmem (addrOf workerIdTlsIndexLabel) := hE.jobs.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, ⟨-, -, htab, -⟩, -⟩ := hE.pre
  obtain ⟨⟨x1, -⟩, -, x3, -⟩ := htab _ tab_mem
  have x3 : NoWrap (tabA : BitVec 64) 16 := x3
  have sl : ∀ {i j}, i < T → j < 128 → InRange buf (128 * T) (off buf (128 * i) + BitVec.ofNat 64 j) := fun {i j} hi hj ↦ by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have keep : ∀ q, InRange buf (128 * T) q → (s.dmem.get? q).isSome := fun q hq ↦ L.kept q (mapped_in bm hq)
  refine ⟨fun cell' c1 c2 ↦ ?_, fun w hw' ↦ hz w hw', ?_, roA (tlsA, 16) List.mem_cons_self t2 (Nat.succ_pos 15)⟩
  · have e : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (fr_off (m0 := m0) o 8).symm
    have e2 : ∀ o, fr m0 o + 16#64 = fr m0 (o + 16) := fun o ↦ (fr_off (m0 := m0) o 16).symm
    refine ⟨hw.w960, by show WordAt _ (fr m0 960 + 8#64) 8 _; rw [e]; exact hw.w968, hw.w3136, by show WordAt _ (fr m0 3136 + 8#64) 8 _; rw [e]; exact hw.w3144, by show WordAt _ (fr m0 3136 + 16#64) 8 _; rw [e2]; exact hw.w3152,
      hw.w1504, hw.w400, by show WordAt _ (fr m0 400 + 8#64) 8 _; rw [e]; exact hw.w408, by show WordAt _ (fr m0 496 + 8#64) 8 _; rw [e]; exact hw.w504, by show WordAt _ (fr m0 496 + 16#64) 8 _; rw [e2]; exact hw.w512,
      by show WordAt _ (fr m0 2104 + 8#64) 8 _; rw [e]; exact hw.w2112, by show WordAt _ (fr m0 2104 + 16#64) 8 _; rw [e2]; exact hw.w2120, hle, hw.rows, hw.eqs, bw, hal,
      fun i hi _ ↦ ⟨⟨none, hz i hi⟩, fun j hj ↦ keep _ (sl hi (by omega))⟩, fun i hi ↦ (ro _ (roT i hi)).2, t2, t3.of_agree fun i hi ↦ ?_, fun i hi ↦ (ro _ (roB i hi)).1.trans (x1 i hi), h16, x3,
      roA (tabA, 16) (List.mem_cons_of_mem _ List.mem_cons_self) x3 (Nat.succ_pos 15), fun r hr ↦ ?_, (held_apart h hnew hp hw.rows.1 (by omega) h0).1, (held_apart h hnew he hw.eqs.1 (by omega) h0).1⟩
    · rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + i) by rw [BitVec.ofNat_add]]
      exact (ro _ (roT _ (by omega))).1
    · simp only [ProverAsm.Whir.X64.RecDrain.envRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact frg 960 16 (by decide) (by decide)
      · exact frg 3136 24 (by decide) (by decide)
      · exact frg 1504 8 (by decide) (by decide)
      · exact frg 400 16 (by decide) (by decide)
      · show NoWrap (fr m0 496 + 8#64) 16 ∧ Apart (fr m0 496 + 8#64) 16 _ _
        rw [e]; exact frg 504 16 (by decide) (by decide)
      · show NoWrap (fr m0 2104 + 8#64) 16 ∧ Apart (fr m0 2104 + 8#64) 16 _ _
        rw [e]; exact frg 2112 16 (by decide) (by decide)
      · exact ⟨c1, c2⟩
  · show 128 * T < 2 ^ 62
    exact Nat.lt_trans (h.la.2.2 _ (h.own.live _ hmem)).2.2.2.1 (by decide)

theorem rec_places (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' ((buf, 128 * T) :: own1) m1) :
    RecPlaces (prm58 m0 T cell buf pp ep p eq) (jb58 (prm58 m0 T cell buf pp ep p eq)) :=
  ⟨fun _ hq ↦ .inl hq, fun _ hq ↦ ⟨.inr hq, fun l hl i hi hx ↦ (got_at h).2.1 _ (h.own.live _ List.mem_cons_self) l hl i hi (one_eq hx ▸ hq)⟩⟩

end

end

end ProverAsm.Whir.Rec.Commit
