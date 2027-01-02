module

public import ProverAsm.Whir.Rec.Weights.GlueState
import ProverAsm.Model.Whir.Recursive.Equiv
import ProverAsm.Model.Whir.Induce.Table
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# The glue: the two claims go into the weight (x86-64)

`weights_glued`: in a level that is not the last, from the queries' table (directive 6264, `AtInduced`) each run comes to directive 6511 (`AtGlued`) in the state with which the next level starts, or the process ends at a
refused allocation inside `powers`. The panics on the way (two lengths that differ, a count of `0` threads) have no run.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Rounds
open ProverAsm.Contract.Bus.TableInputs (PowersSpec)
open ProverAsm.Model.Whir.Recursive
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sd N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {k kd kg i : Nat} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E} {st s0 : MachineState}

/-- **The two claims of level `i` are glued into the weight.** Conditions not shown together: no state is given here that meets all the premises. -/
theorem weights_glued (hp : Placed recCode k) (hpd : Placed spanCode kd) (hpg : Placed ProverX64V3Clmul.Whir.WhirGlueClosure0.code kg) (hPo : PowersSpec rt N) (hN : N + (recFrame + 8) ≤ S)
    (hd : DrainSpecMachine rt Sd cell sc.off) (hbud : rt.budget ≤ Sd + drainFrame) (hSd : 904 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hv : a.levels[i]? = some level) (hnx : a.levels[i + 1]? = some next)
    (hop : openedAt keccakF1600 a.levels (recStart a W) i = some (s, z, qs, lam))
    (h : AtInduced rt S σ T pool wp tb cell sc a m0 σ' own i level next before s z qs lam st.data) (hpc : st.pc = Host.addrOf (k + 6264)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + 6511) ∧ levelAt keccakF1600 a.levels (recStart a W) (i + 1) = some (gluedState s z qs lam) ∧
      (∃ σ2 own2, AtGlued rt S σ T pool wp tb cell sc a m0 σ2 own2 i next (gluedState s z qs lam) st'.data) ∧ Reaches s0 st') ∨ StageStop (recStage k) s0 st') st := by
  have hfr : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hl : Whir.ladder a.μ a.ρ = some a.levels := hE.pre.2.2.2.2.2.2.2.1
  have Z := opened_sizes (start := recStart a W) hl hv hnx hop
  obtain ⟨-, hws, hz⟩ := opened_tables (start := recStart a W) hl (by show (stackTableA a.μ a.stack.toArray).size = _; rw [stackTableA, Array.size_ofFn]; rfl) hE.weight.1 hv hop
  obtain ⟨lines', hk⟩ := h.base.kept
  have hmu := Z.mu
  have hn0 : 0 < 2 ^ s.mu := Nat.two_pow_pos _
  have hn31 : 2 ^ s.mu < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) hmu.2
  have s0e : (eqTable z).size = s.w.size := by rw [ProverAsm.Model.Whir.Recursive.size_eqTable, hz, hws]
  have s1e : (inducedTable s qs lam).size = s.w.size := by rw [inducedTable, size_queryTableA, hws]
  -- The three buffers.
  obtain ⟨ptr, hptr, hW, hWh⟩ := h.base.tables.2.2
  obtain ⟨e0, ⟨⟨c0, v0, v8, v16, hcap, -⟩, hE0⟩, hEh⟩ := h.queried.2.2.2.1
  rw [Array.length_toList, s0e, hws] at v16 hcap hEh
  have w2104 : FrWord m0 2104 c0 st.data := ProverAsm.Bus.X64.wordAt_of_usizeAt v0
  have w2112 : FrWord m0 2112 e0.toNat st.data := by
    show WordAt st.data.dmem (fr m0 2112) 8 _
    rw [show fr m0 2112 = fr m0 2104 + 8#64 from fr_off 2104 8]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt v8
  have w2120 : FrWord m0 2120 (2 ^ s.mu) st.data := by
    show WordAt st.data.dmem (fr m0 2120) 8 _
    rw [show fr m0 2120 = fr m0 2104 + 16#64 from fr_off 2104 16]
    exact ProverAsm.Bus.X64.wordAt_of_usizeAt v16
  obtain ⟨-, pb, -, -, -, hnd, -⟩ := h.base.transcript
  have hne : ptr ≠ e0 ∧ ptr ≠ reg st.data .r12 := by
    obtain ⟨c, hc0, hc⟩ := h.base.capW
    have e184 : frBuf m0 184 464 st.data = [ptr] := by
      unfold frBuf bufAt
      rw [hc.2, ite_eq_right hc0, hptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have e2104 : e0 ∈ frBuf m0 2104 2112 st.data := by
      unfold frBuf bufAt
      rw [w2104.2, ite_eq_right (by omega), w2112.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      exact List.mem_singleton_self _
    unfold levelBufs at hnd
    rw [e184, List.append_assoc, List.append_assoc, List.append_assoc, List.singleton_append] at hnd
    have hx := (List.nodup_cons.mp hnd).1
    exact ⟨fun he ↦ hx (by rw [he]; simp [weightBufs, freshBufs, e2104]), fun he ↦ hx (by rw [he]; simp)⟩
  refine glue_open hp hpd hPo hN (by omega) hE hI htb hk rfl h.span.1 h.span.2 w2104 w2112 w2120 h.size h.queried.2.1 hpc hr (fun st' hs ↦ .inr hs) fun s1 σ1 pw hM1 hpw G1 hpc1 hr1 ↦ ?_
  refine glue_chunks hp H hAr hS8 hE.few.2.2 (Mid.start hM1.kept) G1 (hM1.word h.left.1 (by decide) (by decide)) (hM1.word hptr (by decide) (by decide)) hn0 hn31 hpc1 hr1 fun s2 w hw0 hwn hM2 hf2 R2 hpc2 hr2 ↦ ?_
  have up : ∀ {o v : Nat}, FrWord m0 o v s1.data → clear wroteC o = true → o + 8 ≤ frN → FrWord m0 o v s2.data := fun h1 h2 h3 ↦ hf2.frWord h1 h2 h3
  have hM12 := hM1.trans_keep (hM2.less hM1.sub)
  have es : ∀ {q : BitVec 64} {xs : List E}, EsAt st.data.dmem q xs → Held own q (24 * xs.length) → EsAt s2.data.dmem q xs := fun he hh ↦ (Eqs.ofOwn hM12.same hh).es he
  have G2 : GlueLay m0 e0 (reg st.data .r12) pw c0 s.w.size lam s2.data := by
    rw [hws]
    exact ⟨G1.w136.imp fun c hc ↦ ⟨hc.1, up hc.2 (by decide) (by decide)⟩, up G1.w144 (by decide) (by decide), up G1.w152 (by decide) (by decide), up G1.w3136 (by decide) (by decide), up G1.w3144 (by decide) (by decide), up G1.w3152 (by decide) (by decide),
      up G1.w3184 (by decide) (by decide), up G1.w3192 (by decide) (by decide), up G1.w3200 (by decide) (by decide), (Eqs.ofOwn hM2.same (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)).es G1.pows⟩
  have more : ∀ {q n}, Held own q n → Held ((pw, 72) :: own) q n := fun hh ↦ hh.mono fun b hb _ _ ↦ List.mem_cons_of_mem _ hb
  have hpp : ptr ≠ pw := fun he ↦ by
    obtain ⟨b, hb, hb1, -⟩ := hWh.resolve_left (by rw [hws]; omega)
    exact hpw (own_inj hM1.kept.own hM1.kept.la (List.mem_cons_of_mem _ hb) List.mem_cons_self (hb1.trans he) ▸ hb)
  have hT0 : 0 < T := by
    obtain ⟨⟨_, _, -, -, -, -, t⟩, -⟩ := topo_readOk H hAr hM2.kept
    exact t
  let mid := own.filter fun b ↦ b.1 ≠ ptr
  have hmid : ∀ b, b ∈ mid ↔ b ∈ own ∧ b.1 ≠ ptr := fun b ↦ by simp [mid]
  have w8 : FrWord m0 8 (ProverAsm.Whir.Open.itAt tb).toNat s2.data := hM12.word h.base.inTask (by decide) (by decide)
  refine glue_job H hAr hS8 (W := s.w) (t0 := eqTable z) (t1 := inducedTable s qs lam) (own2 := (pw, 72) :: mid) hE hI htb hp hpg hd hbud hSd hS hT0 hM2.kept w8 G2 (by rw [hws]; exact R2) hw0 (by rw [hws]; exact hwn) (by rw [hws]; exact hn31)
    (es hW (by rw [Array.length_toList]; exact hWh)) (more hWh) List.mem_cons_self (es hE0 (by rw [Array.length_toList, s0e, hws]; exact hEh)) s0e (by rw [hws]; exact more hEh)
    (es h.table (by rw [Array.length_toList, s1e, hws]; exact h.held)) s1e (by rw [hws]; exact more h.held) ⟨hpp, hne⟩ (fun b hb ↦ (List.mem_cons.mp hb).elim (fun he ↦ he ▸ List.mem_cons_self) fun hb ↦ List.mem_cons_of_mem _ ((hmid b).mp hb).1)
    (fun b hb ↦ (List.mem_cons.mp hb).elim (fun he ↦ he ▸ Ne.symm hpp) fun hb ↦ ((hmid b).mp hb).2) hpc2 hr2
    fun s3 σ3 l3 hM3 hW3 hpc3 hr3 ↦ ?_
  have hMa := (hM12.less fun b hb ↦ ((hmid b).mp hb).1).trans_keep (hM3.less fun b hb ↦ List.mem_cons_of_mem _ hb)
  refine .done _ (.inl ⟨hpc3, glued_level hv hnx hop, ⟨σ3, (pw, 72) :: own, ?_⟩, hr3⟩)
  have up3 : ∀ {o v : Nat}, FrWord m0 o v s2.data → clear wroteJ o = true → o + 8 ≤ frN → FrWord m0 o v s3.data := fun h1 h2 h3 ↦ hM3.word h1 h2 h3
  refine glued_of (ptr := ptr) (mid := mid) h (by have := Z.next; omega) hMa.kept hpw hptr hmid hMa.frame hMa.same hMa.held ?_ (glue_size s0e s1e) hW3 hWh
  rw [w2112.2, w2104.2, BitVec.ofNat_toNat, BitVec.setWidth_eq, ← hws]
  refine ⟨G2.w136.imp fun c hc ↦ ⟨hc.1, up3 hc.2 (by decide) (by decide)⟩, up3 G2.w144 (by decide) (by decide), up3 G2.w152 (by decide) (by decide), up3 G2.w3136 (by decide) (by decide), up3 G2.w3144 (by decide) (by decide), up3 G2.w3152 (by decide) (by decide),
    up3 G2.w3184 (by decide) (by decide), up3 G2.w3192 (by decide) (by decide), up3 G2.w3200 (by decide) (by decide), (Eqs.ofOwn hM3.same (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)).es G2.pows⟩

end

#guard_axioms weights_glued

end

end ProverAsm.Whir.Rec.Weights
