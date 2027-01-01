module

public import ProverX64V3Clmul.Shim.StartK.Run
public import ProverX64V3Clmul.Shim.StartK.Vw
import ProverAsm.Heavy

/-!
# `start`'s phase F: the run's `Vec`

From the run's count (`tw`, its two exits `tw_loop` takes) to the return of `vec_with::<RHint>` at
`vw4` (`tw_vw`): the count is the run's length (`runLen_eq`), the result `ALLOC_FAILED` or the
run's `Vec`, owned.

`gC_sv`, `gC_mem`, `gC_lo`: a call's ghosts at the cut it returns to.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-! ## A call's ghosts -/

section
variable [Kraken.Labels] {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)}
  {resM : List (Nat × Nat × Nat)} {env : Env} {d : MachineData} {j : Nat}

theorem gC_sv (h1 : res.find? (fun q ↦ q.2 == j) = none)
    (h2 : resM.find? (fun q ↦ q.2.2 == j) = none) : gC σ res resM env d j = (sv σ j).eval env := by
  unfold gC
  rw [h1]
  simp only
  rw [h2]

theorem gC_mem {q : Nat × Nat × Nat} (h1 : res.find? (fun q ↦ q.2 == j) = none)
    (h2 : resM.find? (fun q ↦ q.2.2 == j) = some q) :
    gC σ res resM env d j = word d.dmem (env.base q.1 + BitVec.ofNat 64 q.2.1) := by
  unfold gC
  rw [h1]
  simp only
  rw [h2]

/-- A call's ghosts below `60`, its substitution and results ghosts from `60`. -/
theorem gC_lo (hσ : σ.all (fun q ↦ decide (60 ≤ q.1)) = true)
    (hr : res.all (fun q ↦ decide (60 ≤ q.2)) = true)
    (hm : resM.all (fun q ↦ decide (60 ≤ q.2.2)) = true) {g : Nat → BitVec 64}
    (henv : env.vars = g) : lo (gC σ res resM env d) = lo g :=
  lo_congr fun j hj ↦ by
    rw [gC_sv (List.find?_eq_none.mpr fun q hq ↦ by
        have := List.all_eq_true.mp hr q hq
        simp only [decide_eq_true_eq] at this
        simp only [beq_iff_eq]; omega)
      (List.find?_eq_none.mpr fun q hq ↦ by
        have := List.all_eq_true.mp hm q hq
        simp only [decide_eq_true_eq] at this
        simp only [beq_iff_eq]; omega), sv_lo hσ hj, ← henv]
    rfl

end

/-! ## The run's length -/

theorem takeWhile_length {α : Type} {p : α → Bool} :
    ∀ (l : List α) (j : Nat) (hj : j ≤ l.length),
      (∀ k (hk : k < j), p (l[k]'(Nat.lt_of_lt_of_le hk hj)) = true) →
      (∀ h : j < l.length, p l[j] = false) → (l.takeWhile p).length = j
  | [], j, hj, _, _ => by simp at hj; simp [hj]
  | a :: l, 0, _, _, hs => by
    rw [List.takeWhile_cons_of_neg (by have := hs (by simp); simpa using this)]
    rfl
  | a :: l, j + 1, hj, hm, hs => by
    rw [List.takeWhile_cons_of_pos (by simpa using hm 0 (by omega)), List.length_cons,
      takeWhile_length l j (by simp at hj; omega) (fun k hk ↦ hm (k + 1) (by omega))
        fun h ↦ hs (by simp; omega)]

/-- **The run's length** `j`: the records before `j` at the first one's `pc`, record `j` (if any)
not. -/
theorem runLen_eq {rest : List (List Nat)} (hne : rest ≠ []) {j : Nat} (hj : j ≤ rest.length)
    (hm : ∀ k < j, pcOf (rest.getD k []) = pcOf (rest.getD 0 []))
    (hs : j < rest.length → pcOf (rest.getD j []) ≠ pcOf (rest.getD 0 [])) : runLen rest = j := by
  obtain ⟨first, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  unfold runLen
  refine takeWhile_length _ j hj (fun k hk ↦ ?_) fun h ↦ ?_
  · have := hm k hk
    rw [List.getD_eq_getElem _ _ (by omega)] at this
    simpa using this
  · have := hs h
    rw [List.getD_eq_getElem _ _ h] at this
    simpa using this

theorem pcOf_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

/-- A run's segment, then the same continuation. -/
theorem Leads.bind_left {α β : Type} {x y : Dec α} {f : α → Dec β} {o : List Bool}
    (h : Leads x o y) : Leads (x >>= f) o (y >>= f) := fun rest ↦ by
  show StateT.bind x f (o ++ rest) = StateT.bind y f rest
  simp only [StateT.bind, h rest]

section
variable [Host] {c : SC}

/-- **Record `j`'s `pc`** at `tw`: the load from region `6`. -/
theorem tw_load (h : SHyp c) {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {s : MachineState} (hA : AtS c tw P g s) {todo : List HeapBlock} (hb : SBase c todo s.data)
    {i : Nat} {rest : List (List Nat)} (hrest : rest = c.A.hints.drop i)
    (h61 : g 61 = BitVec.ofNat 64 (c.pH + 88 * i)) (h65 : g 65 = BitVec.ofNat 64 (88 * (g 66).toNat))
    (hj : (g 66).toNat < rest.length) :
    (Sym.load 6 0 8).eval (tw.envAt c.k g s.data) =
      BitVec.ofNat 64 (pcOf (rest.getD (g 66).toNat [])) := by
  have henv : (tw.envAt c.k g s.data).vars = g := rfl
  have hbase6 : (tw.envAt c.k g s.data).base 6 = g 61 + g 65 := by
    have := hA.m.aliases (.bin .add .W64 (.var 61) (.var 65)) 6 0 (by decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at this
    rw [this]
    simp
  have hlt : i + (g 66).toNat < c.A.hints.length := by
    subst hrest; simp only [List.length_drop] at hj; omega
  simp only [Sym.eval]
  rw [load8, hbase6, h61, h65, BitVec.add_zero,
    show (tw.envAt c.k g s.data).mem0 = s.data.dmem from rfl, rec_word h hb hlt, hrest]

theorem pc_lt (h : SHyp c) {todo : List HeapBlock} {d : MachineData} (hb : SBase c todo d) {i j : Nat}
    (hj : i + j < c.A.hints.length) : pcOf ((c.A.hints.drop i).getD j []) < 2 ^ 64 := by
  rw [← rec_word h hb hj]
  exact LibcWitness.wordOf_lt _ _

/-! ## `tw` to `vw4` -/

/-- **`vw4`'s facts** from `tw`'s and the count's end: the run's count `n = runLen rest`, the
records past it, the result. -/
theorem vw4_post {o : List Bool} {names : List String} {prog : List Op}
    {m : List (Nat × List RHint)} {lists : Nat} {arms : List Nat} {rest : List (List Nat)}
    {g : Nat → BitVec 64} {d : MachineData}
    (hlead : Leads (start c.hd c.ct) o (hintsAt names m rest arms >>= restF c.hd c.ct names prog))
    (hF : FCore c (lo g) d names prog m lists arms []) (hR : RecsAt c prog m (g 61) rest lists)
    (hne : rest ≠ []) (h62 : g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])))
    {g' : Nat → BitVec 64} (hlo : lo g' = lo g) (h61 : g' 61 = g 61) (h62' : g' 62 = g 62)
    (h32 : rest.length < 2 ^ 32) (h68 : (g' 68).toNat = runLen rest) (h60 : (g' 60).toNat = rest.length - runLen rest)
    {d2 : MachineData} {new : List HeapBlock}
    (hb2 : SBase c (nameOpBlocks (lo g) ++ hintsBlocks d.dmem c.mapA ++ [] ++ new) d2)
    (hfr : ∀ o, 48 ≤ o → o < fsz + 8 →
      d2.dmem.get? (c.base + BitVec.ofNat 64 o) = d.dmem.get? (c.base + BitVec.ofNat 64 o))
    (hblk : ∀ b ∈ nameOpBlocks (lo g) ++ hintsBlocks d.dmem c.mapA ++ [], ∀ j < b.2,
      d2.dmem.get? (b.1 + BitVec.ofNat 64 j) = d.dmem.get? (b.1 + BitVec.ofNat 64 j))
    (hout : VwOut 8 40 (g' 68) d2.dmem (c.base + BitVec.ofNat 64 24) new)
    (h69 : g' 69 = word d2.dmem (c.base + BitVec.ofNat 64 24))
    (h70 : g' 70 = word d2.dmem (c.base + BitVec.ofNat 64 24 + 8#64))
    (h71 : g' 71 = word d2.dmem (c.base + BitVec.ofNat 64 24 + 16#64)) :
    PVw4 c g' d2 := by
  obtain ⟨first, tl, rfl⟩ := List.exists_cons_of_ne_nil hne
  have h1 := hR.lists_pos hne
  have hagree : Agree d.dmem d2.dmem (nameOpBlocks (lo g) ++ hintsBlocks d.dmem c.mapA) :=
    fun b hb j hj ↦ hblk b (by simpa using hb) j hj
  have hhdr : AgreeAt d.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
    unfold SC.mapA
    rw [addr_add]
    exact hfr (slot 608 + i) (by simp only [slot]; omega) (by simp only [slot, fsz]; omega)
  obtain ⟨hF', -⟩ := FCore.frame (more' := new) hF h1 hagree hhdr (by simpa using hb2)
  rw [← hlo] at hF'
  have hR' : RecsAt c prog m (g' 61) (first :: tl) lists := by rw [h61]; exact hR
  have h62'' : g' 62 = BitVec.ofNat 64 (pcOf ((first :: tl).getD 0 [])) := by rw [h62', h62]
  rcases hout with ⟨hw0, hby, rfl, hrf⟩ | ⟨hw0, hw16, ⟨hz, -, -⟩ | ⟨-, hq0, hq8, hqb, rfl⟩⟩
  · have hrl := runLen_le (first :: tl)
    refine ⟨o ++ [false], names, prog, m, lists, arms, first :: tl, hR', hne, h68, h60, h62'',
      .inl ⟨by rw [h69, hw0], hby, ⟨hlead.trans fun r ↦ ?_, fun _ ↦ hrf (by rw [h68]; omega)⟩, hF'⟩⟩
    exact Leads.bind_error (f := restF c.hd c.ct names prog) (hintsAt_reserve_fail names m first tl arms) r
  · have := runLen_pos (first := first) (tl := tl)
    omega
  · refine ⟨o ++ [true], names, prog, m, lists, arms, first :: tl, hR', hne, h68, h60, h62'',
      .inr ⟨by rw [h69, hw0], by rw [h71, hw16], by rw [h70]; exact hq0, by rw [h70]; exact hq8,
        hqb, hlead.trans (Leads.bind_left (hintsAt_reserve names m first tl arms)), ?_⟩⟩
    rw [h70]
    exact hF'

/-- **A leaf of `tw` calling `vec_with::<RHint>`**, its substitution `σs` giving RBX (`60`) and
RBP (`68`), the count in RSI: the return at `vw4`. -/
theorem tw_vw_leaf (h : SHyp c) (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.rhintSym 8 40 c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c tw (PTw c) g s) {S : SState}
    {s1 : MachineState} (hm : Match (tw.envAt c.k g s.data) S s1.data)
    (hpc : Stop.Ok (tw.envAt c.k g s.data) c.k s1 (.call Callees.VecWith.rhintSym 365))
    {σs : List (Nat × Sym)} (hσ : σs.all (fun q ↦ decide (60 ≤ q.1)) = true)
    (h61σ : σs.lookup 61 = none) (h62σ : σs.lookup 62 = none)
    (hw : writesWithin S [(0, 0, 8)] = true) (hrsp0 : S.reg .rsp = some (.ptr 0 (0 : Nat)))
    (hrdi0 : S.reg .rdi = some (.ptr 0 (24 : Nat)))
    (hok : callOk2 σs [] vwM tw vw4 6 S [(0, 0, 8)] [(0, 24, 48)] [] = true)
    (hcv : (tw.dirty ++ [(0, 0, 8)] ++ [(0, 24, 48)]).all (covered σs (exOf [] vwM) tw vw4) = true)
    (hrsi : reg s1.data .rsi = (sv σs 68).eval (tw.envAt c.k g s.data))
    (hcnt : ∀ (rest : List (List Nat)) (i : Nat), rest = c.A.hints.drop i → rest ≠ [] →
      rest.length < 2 ^ 32 → (g 60).toNat = rest.length →
      g 62 = BitVec.ofNat 64 (pcOf (rest.getD 0 [])) →
      g 63 = BitVec.ofNat 64 (88 * rest.length) → g 64 = g 60 → (g 66).toNat < rest.length →
      g 65 = BitVec.ofNat 64 (88 * (g 66).toNat) →
      (∀ j < (g 66).toNat, pcOf (rest.getD j []) = pcOf (rest.getD 0 [])) →
      ((Sym.load 6 0 8).eval (tw.envAt c.k g s.data) =
        BitVec.ofNat 64 (pcOf (rest.getD (g 66).toNat []))) →
      (∀ j < rest.length, pcOf (rest.getD j []) < 2 ^ 64) →
      ((sv σs 68).eval (tw.envAt c.k g s.data)).toNat = runLen rest ∧
        ((sv σs 60).eval (tw.envAt c.k g s.data)).toNat = rest.length - runLen rest) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c vw4 (PVw4 c) (gC σs [] vwM (tw.envAt c.k g s.data) s2.data) s2) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, hlead, hF, hR, hne, h60, h62, h63, h64, h66, h65,
    hpre⟩ := hA.p
  obtain ⟨i, hrest, h61⟩ := hR.1
  obtain ⟨hlen, h32⟩ := rest_facts h hrest hne
  have henv : (tw.envAt c.k g s.data).vars = g := rfl
  have hpcs : ∀ j < rest.length, pcOf (rest.getD j []) < 2 ^ 64 := fun j hj ↦ by
    rw [hrest]; exact pc_lt h hF.base (by omega)
  obtain ⟨hc68, hc60⟩ := hcnt rest i hrest hne h32 h60 h62 h63 h64 h66 h65 hpre
    (tw_load h hA hF.base hrest h61 h65 h66) hpcs
  have hb0 : (tw.envAt c.k g s.data).base 0 = c.base := Env.base_eq (base0 rfl hA.fixed s.data _)
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  -- Region 6, record `j`, is held.
  have hheld : ∀ r b n, 6 ≤ r → (tw.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ j < n,
      c.Held (b + BitVec.ofNat 64 j) := fun r b n hr hb j hj ↦ by
    have hr6 : r = 6 := by
      by_contra hne'
      rw [show (tw.envAt c.k g s.data).regions = tw.regions g from rfl, tw_regions,
        List.getElem?_eq_none (by simp; omega)] at hb
      cases hb
    subst hr6
    have hbe : (tw.envAt c.k g s.data).base 6 = b := Env.base_eq hb
    have hn88 : n = 88 := by
      rw [show (tw.envAt c.k g s.data).regions = tw.regions g from rfl, tw_regions] at hb
      simp at hb
      exact hb.2.symm
    subst hn88
    have hal := hA.m.aliases (.bin .add .W64 (.var 61) (.var 65)) 6 0 (by decide)
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at hal
    have hb6 : b = BitVec.ofNat 64 (c.pH + 88 * (i + (g 66).toNat)) := by
      rw [← hbe, ← show g 61 + g 65 = (tw.envAt c.k g s.data).base 6 by rw [hal]; simp, h61, h65,
        ← BitVec.ofNat_add]
      congr 1
      ring
    rw [hb6]
    exact rec_held h (by omega) hj
  refine vw_call h (by decide) hvw rfl rfl rfl hA hF.base hheld hm hpc hw (by decide +kernel)
    hrsp0 hrdi0 rfl hok (by decide) rfl rfl hcv fun d2 new hb2 hfr hblk _ hout ↦ ?_
  have hsv : ∀ j, j ≠ 69 → j ≠ 70 → j ≠ 71 →
      gC σs [] vwM (tw.envAt c.k g s.data) d2 j = (sv σs j).eval (tw.envAt c.k g s.data) :=
    fun j h1 h2 h3 ↦ gC_sv rfl (by simp [vwM, h1.symm, h2.symm, h3.symm])
  have hmem : ∀ j o, (0, o, j) ∈ vwM → gC σs [] vwM (tw.envAt c.k g s.data) d2 j =
      word d2.dmem (c.base + BitVec.ofNat 64 o) := fun j o hj ↦ by
    simp only [vwM, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hj
    rcases hj with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;>
      rw [gC_mem rfl rfl, hb0]
  have h8 : c.base + BitVec.ofNat 64 24 + 8#64 = c.base + BitVec.ofNat 64 32 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
  have h16 : c.base + BitVec.ofNat 64 24 + 16#64 = c.base + BitVec.ofNat 64 40 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addr_add]
  refine vw4_post hlead hF ⟨⟨i, hrest, h61⟩, hR.2⟩ hne h62
    (gC_lo hσ rfl (by decide) henv)
    (by rw [hsv 61 (by decide) (by decide) (by decide)]; unfold sv; rw [h61σ]; rfl)
    (by rw [hsv 62 (by decide) (by decide) (by decide)]; unfold sv; rw [h62σ]; rfl) h32
    (by rw [hsv 68 (by decide) (by decide) (by decide)]; exact hc68)
    (by rw [hsv 60 (by decide) (by decide) (by decide)]; exact hc60) hb2 (fun o h48 ho ↦ ?_)
    hblk ?_ (hmem 69 24 (by simp [vwM])) (by rw [h8]; exact hmem 70 32 (by simp [vwM]))
    (by rw [h16]; exact hmem 71 40 (by simp [vwM]))
  · have hx : (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o := toNat_add_ofNat _ _ (by omega)
    refine hfr _ (inFrame_of h (o := o) (n := 1) (by decide) (by omega) ?_) ?_ ?_
    · show (c.base + BitVec.ofNat 64 o - (c.base + BitVec.ofNat 64 o)).toNat < 1
      simp
    · rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), hx,
        toNat_add_ofNat _ _ (by omega)]
      omega
    · rintro ⟨q, hq, b, sz, hb, h1, h2⟩
      simp only [List.mem_singleton] at hq
      subst hq
      rw [show (tw.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) from
        base0 rfl hA.fixed s.data _] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h2
      omega
  · rw [hsv 68 (by decide) (by decide) (by decide), ← hrsi]
    exact hout

/-- **The count's two ends** at `vec_with::<RHint>`: `tw_loop`'s continuation, from `vw4`'s. -/
theorem tw_vw (h : SHyp c) (hvw : Callees.VecWith.VwSpecAl Callees.VecWith.rhintSym 8 40 c.rt c.S)
    {Q : MachineState → Prop} {x : BitVec 64}
    (kVw4 : ∀ g s, AtS c vw4 (PVw4 c) g s → g 61 = x → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c tw (PTw c) g s → g 61 = x → ∀ s1 : MachineState,
      (Match (tw.envAt c.k g s.data) wTw.S1 s1.data ∧
        CondsOk (tw.envAt c.k g s.data) [(SBool.cmp .ult .W64 (.var 60) (.var 66), false),
          ((SBool.cmp .eq .W64 (.load 6 0 8) (.var 62)).not, true)] ∧
        Stop.Ok (tw.envAt c.k g s.data) c.k s1
          (.call "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_" 365)) ∨
      (Match (tw.envAt c.k g s.data) wTw.S4 s1.data ∧
        CondsOk (tw.envAt c.k g s.data) [(SBool.cmp .ult .W64 (.var 60) (.var 64), false),
          ((SBool.cmp .eq .W64 (.var 63) (.bin .add .W64 (.lit 88) (.var 65))).not, false),
          ((SBool.cmp .eq .W64 (.load 6 0 8) (.var 62)).not, false)] ∧
        Stop.Ok (tw.envAt c.k g s.data) c.k s1
          (.call "_RINvCs4d0hOShpCcT_17leanvm_prover_pin8vec_withNtCsd8h9mZOP97a_3isa5RHintEB2_" 365)) →
      Eventually (step1 Host.exe) Q s1 := by
  intro g s hA hx s1 hleaf
  have henv : (tw.envAt c.k g s.data).vars = g := rfl
  rcases hleaf with ⟨hm, hc, hpc⟩ | ⟨hm, hc, hpc⟩
  · obtain ⟨hw, hrsp0, hrdi0, hrsi, hok⟩ := twVw1_ok
    refine (tw_vw_leaf h hvw hA hm hpc (σs := σVw1) (by decide) rfl rfl hw hrsp0 hrdi0 hok
      (by decide +kernel) (by unfold NativeRustcX64.reg; rw [hm.regs .rsi (.var 66) hrsi]; rfl)
      fun rest i hrest hne h32 h60 h62 h63 h64 h66 h65 hpre hload hpcs ↦ ?_).bind
      fun s2 h2 ↦ kVw4 _ s2 h2 (by
        rw [gC_sv rfl rfl]; unfold sv; rw [show σVw1.lookup 61 = none from rfl]; exact hx)
    have hult : BitVec.ult (g 60) (g 66) = false := by
      have := hc.1; simpa [SBool.eval, CmpOp.apply, Sym.eval, henv] using this
    have hle : (g 66).toNat ≤ (g 60).toNat := by
      simpa only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt] using hult
    have hne' := cond_ne hc.2.1
    rw [hload] at hne'
    have hrun : runLen rest = (g 66).toNat := runLen_eq hne (by omega) hpre fun hj he ↦
      hne' (by
        show _ = (Sym.var 62).eval (tw.envAt c.k g s.data)
        rw [show (Sym.var 62).eval (tw.envAt c.k g s.data) = g 62 from rfl, h62, he])
    refine ⟨by rw [hrun]; rfl, ?_⟩
    show (BinOp.apply .sub .W64 (g 60) (g 66)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hle), hrun, h60]
  · obtain ⟨hw, hrsp0, hrdi0, hrsi, hok⟩ := twVw4_ok
    refine (tw_vw_leaf h hvw hA hm hpc (σs := σVw4) (by decide) rfl rfl hw hrsp0 hrdi0 hok
      (by decide +kernel) (by unfold NativeRustcX64.reg; rw [hm.regs .rsi (.var 64) hrsi]; rfl)
      fun rest i hrest hne h32 h60 h62 h63 h64 h66 h65 hpre hload hpcs ↦ ?_).bind
      fun s2 h2 ↦ kVw4 _ s2 h2 (by
        rw [gC_sv rfl rfl]; unfold sv; rw [show σVw4.lookup 61 = none from rfl]; exact hx)
    have heq := cond_eq hc.2.2.1
    rw [hload] at heq
    have hpj : pcOf (rest.getD (g 66).toNat []) = pcOf (rest.getD 0 []) := by
      have e : BitVec.ofNat 64 (pcOf (rest.getD (g 66).toNat [])) = g 62 := heq
      rw [h62] at e
      exact pcOf_inj (hpcs _ h66) (hpcs 0 (by omega)) e
    have h88 := cond_eq hc.2.1
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, henv] at h88
    rw [h63, h65, BitVec.add_comm, ofNat88] at h88
    have hn : rest.length = (g 66).toNat + 1 :=
      Nat.eq_of_mul_eq_mul_left (by decide : 0 < 88)
        (pcOf_inj (lt64_88 h32) (lt64_88 (by omega)) h88)
    have hrun : runLen rest = rest.length := runLen_eq hne (Nat.le_refl _) (fun k hk ↦ by
        rcases Nat.lt_or_ge k (g 66).toNat with hk' | hk'
        · exact hpre k hk'
        · rw [show k = (g 66).toNat by omega]; exact hpj)
      fun h ↦ absurd h (Nat.lt_irrefl _)
    refine ⟨by show (g 64).toNat = _; rw [h64, hrun, h60], ?_⟩
    show (BinOp.apply .sub .W64 (g 60) (g 64)).toNat = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h64, BitVec.sub_self, hrun]
    simp

end

end

#guard_axioms head4_step
#guard_axioms tw_loop
#guard_axioms tw_vw
#guard_axioms vw_call
#guard_axioms base_call

end ProverX64V3Clmul.Shim.StartK
