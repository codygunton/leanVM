module

public import ProverAsm.Whir.Rec.Weights.FoldCalls
public import ProverAsm.Whir.Rec.Weights.GlueWalks
public import ProverAsm.Whir.Rec.Weights.GlueMem
public import ProverAsm.Whir.Rec.Weights.FoldState
public import ProverAsm.Whir.Rec.Commit.Small
public import ProverAsm.Whir.Rec.Kit.PowersCall
import all ProverAsm.Whir.Rec.Weights.GlueWalks
import ProverAsm.Whir.Rec.Grind.EdgePowers
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The glue: the two claims side by side and the powers of `λ` (x86-64)

`glue_open`: from the queries' table (directive 6264) each run drops the span, lays the equality table's `Vec` and the queries' table side by side from `3136(%rsp)` and comes to the return of `powers` (6296), or ends at
a refused allocation inside it.
-/

namespace ProverAsm.Whir.Rec.Weights

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Contract.Bus.TableInputs (PowersSpec powersLabel)
open LeanVM.Parameters LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the code writes from 6264 to 6296. -/
def wroteO : List (Nat × Nat) := [(136, 160), (1168, 1176), (1200, 1208), (3136, 3232)]

/-- **The two claims and the powers** in the frame: the tables at `e0` and `e1`, of `n` scalars, the powers of `λ` at `pw`. `c0`: the capacity of the first table. -/
structure GlueLay [Kraken.Labels] (m0 : MachineData) (e0 e1 pw : BitVec 64) (c0 n : Nat) (lam : E) (m : MachineData) : Prop where
  w136 : ∃ c, c ≠ 0 ∧ FrWord m0 136 c m
  w144 : FrWord m0 144 pw.toNat m
  w152 : FrWord m0 152 3 m
  w3136 : FrWord m0 3136 c0 m
  w3144 : FrWord m0 3144 e0.toNat m
  w3152 : FrWord m0 3152 n m
  w3184 : FrWord m0 3184 n m
  w3192 : FrWord m0 3192 e1.toNat m
  w3200 : FrWord m0 3200 n m
  pows : EsAt m.dmem pw (powers lam 3)

end

public section

theorem powersG_mem : powersLabel ∈ recCallees := callee_of_site 6295 (by decide +kernel) (by decide +kernel)

def limD : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 3144, 3184)]
def limP : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 1176, 1184), (0, 1208, 1216), (0, 3144, 3240)]

theorem wO_lims : writesWithin wD.S0 limD = true ∧ writesWithin wP.S0 limP = true := by decide +kernel

section
variable [Host] {rt : Runtime} {S Sr N : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kd c0 n : Nat} {e0 e1 : BitVec 64} {lam : E} {st s0 : MachineState}

/-- **To the return of `powers`.** -/
theorem glue_open (hp : Placed recCode k) (hpd : Placed spanCode kd) (hPo : PowersSpec rt N) (hN : N + (recFrame + 8) ≤ S) (hS : 40 + (recFrame + 8) ≤ S)
    (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data)
    (r12 : reg st.data .r12 = e1) (w1504 : FrWord m0 1504 2 st.data) (w1536 : FrWord m0 1536 0 st.data) (w2104 : FrWord m0 2104 c0 st.data) (w2112 : FrWord m0 2112 e0.toNat st.data) (w2120 : FrWord m0 2120 n st.data)
    (w848 : FrWord m0 848 n st.data) (hlam : EAt st.data.dmem (fr m0 2656) lam) (hpc : st.pc = Host.addrOf (k + 6264)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (stop : ∀ st', StageStop (recStage k) s0 st' → R st')
    (cont : ∀ st' σ2 pw, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ2 lines' ((pw, 72) :: own) wroteO st'.data → (pw, 72) ∉ own →
      GlueLay m0 e0 e1 pw c0 n lam st'.data → st'.pc = Host.addrOf (k + 6296) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hE0 : ∀ m : MachineData, Extra S m0 m [] := fun m ↦ ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  have fin : ∀ {lim : List (Nat × Nat × Nat)}, (lim.all fun p ↦ p.1 == 0 && Nat.ble (p.2.2 + 40) recFrame) = true → ∀ {es : List (BitVec 64 × Nat)} {o o' : List (BitVec 64 × Nat)} (p : Nat × Nat × Nat), p ∈ lim → (p.1 = 0 ∧ p.2.2 + 40 ≤ recFrame) ∨
      ∃ i r, p.1 = i + 1 ∧ es[i]? = some r ∧ p.2.2 ≤ r.2 ∧ ∃ c ∈ o, c ∉ o' ∧ ∀ q, InRange r.1 r.2 q → InRange c.1 c.2 q := by
    intro lim h es o o' p hp
    have := List.all_eq_true.mp h _ hp
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact .inl this
  -- The span's drop.
  let g0 := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [e1]
  have hA0 : WideAt m0 recFrame [] atD g0 := rfl
  refine seg_walk H hS8 hp hk wD hA0 (hE0 _) hpc (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl1 hr1 ↦ ?_, trivial⟩
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r12)
  · simp only [atD, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, w1504⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, w1536⟩⟩
  obtain ⟨hM1, fw1, rg1, rp1⟩ := seg_leaf (own1 := own) H hAr hS8 hk hA0 (hE0 _) (fun _ h ↦ h) hl1 (f' := recFrame + 8) (o := 0) rfl (by omega) wO_lims.1 (fin (by decide))
  have v3136 := fw1 (o := 3136) (v := .lit 2) (by decide +kernel)
  have g1 : reg s1.data .rdi = fr m0 3136 := rp1 .rdi rfl
  have hst : StackOk s1.data 40 := (hM1.kept.rtPre H (by omega) (Sr := 40) (by omega)).1
  obtain ⟨n1, n2⟩ := frame_nat H hM1.kept hS8 (o := 3136) (by decide)
  have hrs := H.rsp
  have hsubr : (rspOf s1.data - BitVec.ofNat 64 40).toNat = (rspOf m0).toNat - (recFrame + 8) - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), n2]
  have hsp := span_spec hpd hst (by rw [g1]; exact v3136) (by rw [g1]; unfold NoWrap; omega) (by rw [g1]; unfold Apart; omega)
  rw [show (⟨s1.data, Kraken.label! spanL⟩ : MachineState) = s1 from by rw [← hl1.2.2.1]] at hsp
  refine (eventually_reaches hsp).bind fun s2 ⟨hQ, hr12⟩ ↦ ?_
  have hr2 := hr1.trans hr12
  have hM2 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ' lines' own (frOf limD) s2.data := hM1.quiet H hAr (by omega) hQ
  have hpc2 : s2.pc = Host.addrOf (k + 6272) := hQ.pc.trans hl1.2.2.2
  have r12' : reg s2.data .r12 = e1 := (hQ.saved.1 .r12 rfl).trans (rg1 .r12 rfl)
  -- The claims side by side.
  have mv : ∀ {o x : Nat}, clear (frOf limD) o = true → o + 8 ≤ frN → FrWord m0 o x st.data → FrWord m0 o x s2.data := fun hc ho hw ↦ hM2.word hw hc ho
  let g2 := gv s2.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) [e1, BitVec.ofNat 64 c0, e0, BitVec.ofNat 64 n, BitVec.ofNat 64 n]
  have hA2 : WideAt m0 recFrame [] atP g2 := rfl
  refine seg_walk H hS8 hp hM2.kept wP hA2 (hE0 _) hpc2 (fun p hp' ↦ ?_) (fun w' hw' ↦ ?_) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ ?_) ⟨rfl, trivial⟩ hr2 ⟨fun s3 hl3 hr3 ↦ ?_, trivial⟩
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact .inl rfl
    · exact .inr (.inr r12')
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hw'
    rcases hw' with rfl | rfl | rfl | rfl
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (mv (o := 2104) (by decide) (by decide) w2104)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, mv (o := 2112) (by decide) (by decide) w2112⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (mv (o := 2120) (by decide) (by decide) w2120)⟩⟩
    · exact ⟨rfl, .inl ⟨rfl, by decide, word_nat (mv (o := 848) (by decide) (by decide) w848)⟩⟩
  · simp only [atP, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl
    · exact wide_aligned H hA2 (by decide) (by omega) (o := 3136) (by decide) (by decide)
    · exact wide_aligned H hA2 (by decide) (by omega) (o := 2864) (by decide) (by decide)
  obtain ⟨hM3, fw3, rg3, rp3⟩ := seg_leaf H hAr hS8 hM2.kept hA2 (hE0 _) hM2.sub hl3 (f' := recFrame + 8) (o := 0) rfl (by omega) wO_lims.2 (fin (by decide))
  have hM3 := hM2.trans_keep hM3
  have nn : ∀ {x o : Nat}, FrWord m0 o x st.data → (BitVec.ofNat 64 x).toNat = x := fun {x o} h ↦ nat64 (h.2 ▸ wordOf_lt _ _)
  have u3136 : FrWord m0 3136 c0 s3.data := by have := fw3 (o := 3136) (v := .var 19) (by decide +kernel); rwa [show (Sym.eval (atP.envAt k g2 s2.data) (.var 19)).toNat = c0 from nn w2104] at this
  have u3144 : FrWord m0 3144 e0.toNat s3.data := fw3 (o := 3144) (v := .var 20) (by decide +kernel)
  have u3152 : FrWord m0 3152 n s3.data := by have := fw3 (o := 3152) (v := .var 21) (by decide +kernel); rwa [show (Sym.eval (atP.envAt k g2 s2.data) (.var 21)).toNat = n from nn w2120] at this
  have u3184 : FrWord m0 3184 n s3.data := by have := fw3 (o := 3184) (v := .var 22) (by decide +kernel); rwa [show (Sym.eval (atP.envAt k g2 s2.data) (.var 22)).toNat = n from nn w848] at this
  have u3192 : FrWord m0 3192 e1.toNat s3.data := fw3 (o := 3192) (v := .var 18) (by decide +kernel)
  have u3200 : FrWord m0 3200 n s3.data := by have := fw3 (o := 3200) (v := .var 22) (by decide +kernel); rwa [show (Sym.eval (atP.envAt k g2 s2.data) (.var 22)).toNat = n from nn w848] at this
  -- The powers.
  have hdi : reg s3.data .rdi = slot m0 recFrame 136 := rp3 .rdi (o := 136) rfl
  have hsi : reg s3.data .rsi = slot m0 recFrame 2656 := rp3 .rsi (o := 2656) rfl
  have hdx : (reg s3.data .rdx).toNat = 3 := congrArg BitVec.toNat (rg3 .rdx (v := .lit 3) rfl)
  have hlam1 : EAt s3.data.dmem (fr m0 2656) lam := (hM3.frame.fr (o := 2656) (n := 24) (by decide) (by decide)).bytes (Nat.le_of_eq (NativeProver.Transcript.length_toBytes lam)) hlam
  refine call_step (ProverAsm.Whir.Rec.Grind.abort_in (hPo σ' lam 3)) hl3.2.2.1 (powers_pre hE hI htb hM3.kept (by decide) (by decide) hN (by decide) (by decide) (by decide) hdi hsi hdx (by decide) hlam1) hr3
    (fun s4 hpc4 hsp4 hq4 hr4 ↦ ?_) fun st' h1 h2 ↦ stop _ (rec_sub powersG_mem hr3 hl3.2.2.1 h1 h2)
  obtain ⟨σ2, pw, hk4, hf4, hs4, hsv, hpse, hv⟩ := powers_back (f' := recFrame) H hAr hM3.kept (by decide) hN (by decide) hdi (by decide) hq4 (ProverAsm.Whir.Rec.Grind.rsp_back hM3.kept.rsp hsp4)
  have hM4 : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ2 lines' ((pw, 72) :: own) wroteO s4.data :=
    ⟨⟨hk4, (hM3.frame.trans hf4).mono (by decide), hM3.same.trans hs4, fun _ h ↦ List.mem_cons_of_mem _ h⟩, fun q hq ↦ by
      rw [← hM3.state q hq, ← eq_add_off (a := a.ps) (q := q)]
      exact hpse _ hq⟩
  have up : ∀ {o x : Nat}, clear [(136, 160)] o = true → o + 8 ≤ frN → FrWord m0 o x s3.data → FrWord m0 o x s4.data := fun hc ho hw ↦ hf4.frWord hw hc ho
  obtain ⟨hvv, hve⟩ := hv
  have hlen : (powers lam 3).length = 3 := rfl
  obtain ⟨cap, v0, v8, v16, hcap, -⟩ := hvv
  rw [hlen] at v16 hcap
  have f0 : FrWord m0 136 cap s4.data := ProverAsm.Bus.X64.wordAt_of_usizeAt v0
  have f8 : FrWord m0 144 pw.toNat s4.data := by show WordAt s4.data.dmem (fr m0 144) 8 _; rw [show fr m0 144 = slot m0 recFrame 136 + 8#64 from fr_off 136 8]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt v8
  have f16 : FrWord m0 152 3 s4.data := by show WordAt s4.data.dmem (fr m0 152) 8 _; rw [show fr m0 152 = slot m0 recFrame 136 + 16#64 from fr_off 136 16]; exact ProverAsm.Bus.X64.wordAt_of_usizeAt v16
  exact cont s4 σ2 pw hM4 (List.nodup_cons.mp (own_nodup hk4.own hk4.la)).1 ⟨⟨cap, by omega, f0⟩, f8, f16, up (by decide) (by decide) u3136, up (by decide) (by decide) u3144, up (by decide) (by decide) u3152, up (by decide) (by decide) u3184,
    up (by decide) (by decide) u3192, up (by decide) (by decide) u3200, hve⟩ (hpc4.trans hl3.2.2.2) hr4

end

#guard_axioms glue_open

end

end ProverAsm.Whir.Rec.Weights
