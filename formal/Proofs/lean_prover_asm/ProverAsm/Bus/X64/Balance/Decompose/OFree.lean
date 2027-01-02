module

public import ProverAsm.Bus.X64.Balance.Decompose.OFormW
public import ProverAsm.Bus.X64.Balance.Decompose.KFree
import ProverAsm.Bus.X64.Balance.LayoutsPre
import ProverAsm.Bus.X64.Balance.Forms.Step
import ProverAsm.Bus.X64.Balance.Forms.StepA
import ProverAsm.Bus.X64.Balance.Edge

/-!
# `decompose_prove`'s owned blocks: the block's end, the selector's bits freed

`bits_free`: with all the coordinates done and a selector with bits the code frees their buffer, to `cFr s` with the forms of the first `b + 1` blocks (`PH s b`); `cFr_walk`: on to the blocks loop's head.
`psel_done`: with no bits there is no buffer, and the facts are those of the loop's head.
-/

namespace ProverAsm.Bus.X64.Balance.Decompose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Model.Bus.Balance LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Prover
open ProverX64V3Clmul.Bus.LeafProveBalance (code jumpTargets)

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {o : Origin} {m0 : MachineData}

omit [Host] in
/-- With no selector's bits an owned block writes the jobs' block alone. -/
theorem oW_none {s b : Nat} (h0 : selLen a s b = 0) : oW a s b = jobsW := funext fun g => by unfold oW selB; rw [ite_eq_left h0, List.append_nil]

/-- The first eight regions of a cut of the blocks loop: no byte of a block handed out since the entry. -/
theorem low_src (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {B : Cut2} {ext : List (Nat × Nat)} (hBrs : B.rs = c0.rs ++ (140, 16) :: ext) (hlab : B.labels = c0.labels) (hborn : ∀ r ∈ B.born, 8 ≤ r)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) H B P g st (rtRel (widen a σ0).own))
    (h140 : g 140 = nibAt) {r : Nat} {b : BitVec 64} {n : Nat} (h7 : r < 8) (hb' : (B.regions g)[r]? = some (b, n)) : ∀ i < n, ¬((widen a σ0).own (b + BitVec.ofNat 64 i) ∨ Unm m0 (b + BitVec.ofNat 64 i)) := by
  intro i hi
  have hq := hA.outer r b n hb' (fun hr => by have := hborn r hr; omega) i hi
  rcases Nat.lt_or_ge r 7 with h7' | h7'
  · rcases c0_reg h hA hBrs hlab h7' hb' with ⟨rfl, rfl, rfl⟩ | ⟨-, he⟩
    · obtain ⟨hm, hn, -⟩ := frame_entry h.toBalanceEntry hS hi
      exact not_srcW hm hn fun hp => hq (pb_out h hS hp)
    · exact not_srcW (he i hi).1 (he i hi).2.1 fun hp => hq (pb_out h hS hp)
  · obtain rfl : r = 7 := by omega
    rw [Cut.regions_get, show B.rs[7]? = some (140, 16) by rw [hBrs, c0_rs]; rfl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    rw [h140] at hq ⊢
    obtain ⟨-, hmap, -⟩ := nib_facts h hS
    obtain ⟨-, hown, -⟩ := h.regionsRo.entry (r := (nibAt, 16)) (List.mem_append_right _ nib_region)
    exact not_srcW (hmap i hi) (hown i hi) fun hp => hq (pb_out h hS hp)

/-- **`free` of the selector's bits** (5226). -/
theorem bits_free (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hfree : FreeSpec rt Sr) {s b : Nat} (hs : s < 3) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A P g st (rtRel (widen a σ0).own))
    {ext : List (Nat × Nat)} (hArs : A.rs = c0.rs ++ (140, 16) :: ext) (hAlab : A.labels = c0.labels) (hborn : ∀ r ∈ A.born, 8 ≤ r) (h140 : g 140 = nibAt)
    {lf : Leaf} {σg : List (Nat × Sym)} {ws : List Write} (hok : leafOk A (.callTo (cbFb s σg ws)) lf = true) {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call "free" 5227)
    (hgσ : ∀ j, gOf σg (A.envAt k g st.data) j = g j) (h0' : selLen a s b ≠ 0) {acc : List E × E × List E → List ColumnClaim → Array BusForm × List (Nat × Nat)} (hacc : ∀ r cs, acc r cs = blocksRun a r s cs (b + 1))
    (hP1 : PSide rt S σ0 m0 a o s (oW a s b) (BlkFacts m0 a s b acc) g st1.data)
    (h8 : ∀ σ L, RtAt rt (widen a σ0) m0 σ st1.data → Blocks (widen a σ0) m0 σ st1.data (selB a s b g ++ L) → (∀ l < 3, (g (78 + l), 432) ∈ L) → ∀ r b' n, 8 ≤ r → (A.regions g)[r]? = some (b', n) →
      ∀ i < n, ¬σ.own (b' + BitVec.ofNat 64 i) ∧ ¬scratchRet m0 S (b' + BitVec.ofNat 64 i) ∧ ¬InBlk (selB a s b g) (b' + BitVec.ofNat 64 i)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cFr s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) st1 := by
  have hS : fsz ≤ S := by omega
  have h0 : A.rs[0]? = some (17, fsz + 72) := by rw [hArs, c0_rs]; rfl
  obtain ⟨-, -, -, hrsp⟩ := leafOk_call_low hok
  have hσ := leafOk_call_sigma (c := cbFb s σg ws) rfl hok
  have hm := hl.1
  have hrsp1 := call_rsp hA h0 hm hrsp
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  obtain ⟨hdf1, hin1, hag1, σ, hPI⟩ := id hP1
  obtain ⟨hrt1, hk01, -, -, -, -, -, -, -, -, -, _, -, -, L1, -, -, -, hB1, -, -, ⟨-, hX1⟩, -⟩ := id hPI
  have hsel : selB a s b g = [(g 100, 24 * selLen a s b)] := by unfold selB; rw [ite_eq_right h0']
  have hselW : ∀ x ∈ selB a s b g, x ∈ oW a s b g := fun x hx => List.mem_append_right _ hx
  have hmem : (g 100, 24 * selLen a s b) ∈ oW a s b g ++ claimsW g ++ L1 := List.mem_append_left _ (List.mem_append_left _ (hselW _ (by rw [hsel]; exact List.mem_singleton_self _)))
  have hblk := hB1.2 _ hmem
  have hsB : ∀ q, InBlk (selB a s b g) q → InBlk (oW a s b g ++ claimsW g ++ L1) q := fun q hq => InBlk.mono (fun x hx => List.mem_append_left _ (List.mem_append_left _ (hselW x hx))) hq
  have hBsel : Blocks (widen a σ0) m0 σ st1.data (selB a s b g ++ (jobsW g ++ claimsW g ++ L1)) := hB1.perm (List.perm_iff_count.mpr fun _ => by simp only [oW, List.count_append]; omega)
  have hrdi : reg st1.data .rdi = g 100 := (hm.regs .rdi (.var 100) (leafOk_call_arg hok (c := cbFb s σg ws) (by simp [cbFb]))).trans rfl
  have hpre : FreePre rt Sr σ (24 * selLen a s b) st1.data ∧ ProverAsm.Runtime.CallRule st1.data := by
    refine ⟨⟨callee_rtPreW h hSr hrsp1 hk01.mem hrt1, .inr ?_⟩, ProverAsm.Runtime.CallRule.of_sub h.toBalanceEntry.align hrsp1 (by decide) hdf1⟩
    rw [hrdi]
    exact ⟨hblk.2.2, hblk.2.1.1, hblk.2.1.2.1, fun i hi hs => stack_srcW h (callee_stack h.toBalanceEntry hSr hrsp1 hs).1 (hblk.2.1.2.2 i hi).1⟩
  have he : callEntry (A.envAt k g st.data) lf.stop = some (Kraken.Labels.label! "free") := by rw [hstop]; rfl
  refine (Balance.At2.callStep (Stp := fun _ => False) hA hok hl he
    (Qc := fun m m' => FreePost rt Sr σ (24 * selLen a s b) m m' ∧ m'.df = false)
    (fun m hm => (hfree σ _ m hm).mono fun _ h => .inl h) hpre
    (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InBlk (selB a s b g) q ∨ (st1.data.dmem.get? q).isNone)
    (H' := Hp σ0 m0) (P' := PH rt S σ0 m0 a o s b) (fun _ _ h => .inl h) fun st2 hq2 => ?_).mono
    fun _ h => h.elim (fun h => ⟨_, h⟩) False.elim
  obtain ⟨⟨σ', hpost, hh⟩, hdf2⟩ := hq2
  obtain ⟨G, hpost, hGj, hkl, hln⟩ : ∃ G : BitVec 64 → Prop, RtPostGive rt Sr σ σ' G (InBlk (selB a s b g)) st1.data st2.data ∧
      (∀ q, G q → InBlk (selB a s b g) q) ∧ (∀ x ∈ σ.live, x ∉ selB a s b g → x ∈ σ'.live) ∧ ∀ x ∈ σ'.live, x ∈ σ.live := by
    rcases hpost with ⟨-, hp, hlv⟩ | ⟨-, hp, hlv⟩
    · exact ⟨_, give_mono hp fun _ h => h.elim, fun _ h => h.elim, fun x hx _ => by rw [hlv]; exact hx, fun x hx => by rwa [hlv] at hx⟩
    · rw [hrdi] at hp hlv
      have hG : ∀ q, InRange (g 100) (24 * selLen a s b) q → InBlk (selB a s b g) q := fun q hq =>
        inBlk_of_inRegions (fun x hx => hB1.nw x (List.mem_append_left _ (List.mem_append_left _ (hselW x hx)))) ⟨_, by rw [hsel]; exact List.mem_singleton_self _, hq⟩
      refine ⟨_, give_mono hp hG, hG, fun x hx hxW => ?_, fun x hx => by rw [hlv] at hx; exact List.mem_of_mem_erase hx⟩
      rw [hlv]
      exact (List.mem_erase_of_ne fun he => hxW (by rw [he, hsel]; exact List.mem_singleton_self _)).mpr hx
  have hregs := regs_ok h hS hArs hAlab hborn hA h140 hrt1 fun r b' n hr hb' t ht => let ⟨h1, h2, _⟩ := h8 σ _ hrt1 hBsel (fun l hl => List.mem_append_right _ (hX1.form l hl)) r b' n hr hb' t ht; ⟨h1, h2⟩
  have hcall := rt_call_eff_mixW (B := cFr s) (g' := (cbFb s σg ws).ghosts A lf.S (A.envAt k g st.data) st2.data)
    (p := 8) h hSr hA h0 hrsp1 hk1 hrt1 hpost (Gx := InBlk (selB a s b g)) (clim := []) (fun q hq => .inr (hGj q hq))
    (fun q hq => (blk_byte hB1 (hsB q hq)).1) (fun _ h => h)
    (fun r b' n hr t ht hc => by
      rcases Nat.lt_or_ge r 8 with h7 | h7
      · have hr' : (A.regions g)[r]? = some (b', n) := hr
        exact low_src h hS hArs hAlab hborn hA h140 h7 hr' t ht (blk_byte hB1 (hsB _ hc)).1
      · exact (h8 σ _ hrt1 hBsel (fun l hl => List.mem_append_right _ (hX1.form l hl)) r b' n h7 hr t ht).2.2 hc) hregs
  have hg' : (cbFb s σg ws).ghosts A lf.S (A.envAt k g st.data) st2.data = g := funext fun j => by
    show gC (sigmaOf A (cbFb s σg ws).B lf.S (exOf (cbFb s σg ws).res (cbFb s σg ws).resM)) (cbFb s σg ws).res (cbFb s σg ws).resM _ _ j = _
    rw [hσ]
    exact hgσ j
  rw [hg'] at hcall ⊢
  have hab := bCut_ab h hS (B := cFr s) (extra := []) (al := []) (g' := g) (k := k) (d := st2.data) rfl rfl rfl (base17 hA) h140 (fun _ hq => nomatch hq)
  refine ⟨hcall, fun q hq => by simp [cbFb] at hq, fresh2_none (by show ((cD s).rs ++ [(140, 16)]).length ≤ 8; rw [List.length_append, show (cD s).rs = c0.rs from rfl, c0_rs]; decide), hab.1, hab.2, ?_⟩
  have hnd : (selB a s b g ++ (jobsW g ++ claimsW g ++ L1)).Nodup := nodup_of_apart hBsel.1 fun x hx => (hBsel.2 x hx).1
  refine PSideG.call h hSr (by omega) hPI hin1 hag1 hdf2 hrsp1 hpost hh (X := selB a s b g) (W' := jobsW) (C' := claimsW) (fun x hx => List.mem_append_left _ (hselW x hx)) (fun q hq => .inr (hGj q hq)) (fun q hq _ => hGj q hq)
    hkl (fun x hx => .inl (hln x hx)) ((List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1)
    (fun x hx => .inl ⟨(List.mem_append.mp hx).elim (fun hx => List.mem_append_left _ (List.mem_append_left _ hx)) fun hx => List.mem_append_right _ hx,
      fun hx' => (List.nodup_append.mp hnd).2.2 x hx' x (List.mem_append_left _ hx) rfl⟩) (fun _ _ _ _ _ => rfl) ?_ ?_ ?_
  · intro cs L hB' hK hCl
    have hB'' : Blocks (widen a σ0) m0 σ st1.data (oW a s b g ++ (claimsW g ++ L)) := by rw [← List.append_assoc]; exact hB'
    exact ClaimsInP.keep hB'.right_mid.nw (fun q hq => hK q (by rw [List.append_assoc]; exact hq.right) fun hx => hB''.not_left hq (InBlk.mono hselW hx)) (fun _ h => List.mem_append_right _ h) hCl
  · intro cs L hB' hK hCl hE
    have hB'' : Blocks (widen a σ0) m0 σ st1.data (oW a s b g ++ (claimsW g ++ L)) := by rw [← List.append_assoc]; exact hB'
    exact hE.stay hB' hK (fun q hq hx => hB''.not_left hq (InBlk.mono hselW hx)) hCl (fun _ _ => rfl) rfl
  · intro r cs L _ hB' hK hq
    have hB'' : Blocks (widen a σ0) m0 σ st1.data (selB a s b g ++ (jobsW g ++ claimsW g ++ L)) := hB'.perm (List.perm_iff_count.mpr fun _ => by simp only [oW, List.count_append]; omega)
    have hJL : ∀ x ∈ jobsW g ++ L, x ∈ jobsW g ++ claimsW g ++ L := fun x hx => mid_mem hx
    have := blkFacts_keep hs (fun _ _ => rfl) (fun x hx => hB''.nw x (List.mem_append_right _ (hJL x hx))) (fun q hq => hK q (by
      refine InBlk.mono (fun x hx => ?_) hq
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hx))
      · exact List.mem_append_right _ hx) (hB''.not_left (InBlk.mono hJL hq))) hq
    unfold BlkFacts at this ⊢
    rw [hacc] at this
    exact this

/-- **`cFr s`'s walk**: the blocks loop's head. -/
theorem cFr_walk (hp : Placed code k) (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {s b : Nat} (hs : s < 3) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cFr s) (PH rt S σ0 m0 a o s b) g st (rtRel (widen a σ0).own)) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) st := by
  have go : ∀ {S0 : SState}, run code jumpTargets cutsK (cFr s).i (cFr s).S = some [⟨[], S0, .at 4871⟩] → cFrChk s S0 = true →
      Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) (cH s) (PH rt S σ0 m0 a o s b) g' st2 (rtRel (widen a σ0).own)) st := fun {S0} hw hc => by
    refine At2.walk hp hA hw ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, plain_edge h hS hA hc hm hpc rfl (bCut_nib hA) ?_⟩, trivial⟩
    exact psideO_leaf h hS (by omega) hA (region0 (c := cFr s) rfl (base17 hA)) hA.p hm (by unfold writesWithin; rw [show S0.mem = _ from leafOk_edge_ws hc]; decide) (fun _ _ => rfl) rfl fun _ _ _ _ _ hB hLk hq =>
      blkFacts_keep hs (fun _ _ => rfl) hB.nw hLk hq
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · exact go w_cFr0 w_cFr0_ok
  · exact go w_cFr1 w_cFr1_ok
  · exact go w_cFr2 w_cFr2_ok

end

end

end ProverAsm.Bus.X64.Balance.Decompose
