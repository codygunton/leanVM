module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.PartInl

/-!
# The dispatch of `pack_products_buckets` in `prove_layer`, `603` to `741` (x86-64)

`part_run`: from the slots and the job to the workers' sums, by either path, or a stop at a refused `calloc` of the closure. `At741`: the run there holds the slots' blocks (`slotB`) too.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Layer (emptyWord)
open ProverX64V3Clmul.KeccakGkr.Layer.Buckets
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The blocks that the workers' slots hold. -/
def slotB (E : PartEnv) (M : PartModel) (T : Nat) (d : DataMem) : List Region := (List.range T).flatMap fun w ↦ (partSlot E M).slots.H w d

/-- **At `741`**, the jobs done by the claims `cs`: the run with the slots' blocks; what `603` has but the word at `80`, which the site takes; each worker's slot empty or with the sums of its claims' tasks, in their order. -/
structure At741 [Host] (k : Nat) (c : LCall) (P d : Nat) (V : WitLayer.WitV) (rounds wt ob sb q : BitVec 64) (lines : Nat → BitVec 64 × Nat) (σc : RtState) (cs : List Claim) (st : MachineState) : Prop where
  at_ : AtL k c lines (slotB (partE c rounds wt ob sb q) (partM c P d V) c.X.T st.data.dmem ++ ((q, 128 * c.X.T) :: blG c P rounds wt ob sb)) c.sp c.pf c.h.proof σc 741 st
  it : FWs c st.data.dmem [(40, c.X.it)]
  words : FWs c st.data.dmem (Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ (W471 c P rounds wt ob).drop 1))
  data : JobData c P d rounds wt ob sb st.data.dmem
  tiles : Tiles c.X.T 0 (c.tk P) cs
  slots : ∀ w < c.X.T, (partSlot (partE c rounds wt ob sb q) (partM c P d V)).After w (cs.filter (·.worker == w)) st.data.dmem
  r12 : reg st.data .r12 = q
  r14 : reg st.data .r14 = BitVec.ofNat 64 c.X.T

end

public section

/-- The blocks of a slot have three sizes. -/
theorem slot_sizes {E : PartEnv} {M : PartModel} {w : Nat} {d : DataMem} :
    (∀ b ∈ (partSlot E M).slots.H w d, 0 < b.2) ∧ List.Pairwise (fun a b ↦ a.2 ≠ b.2) ((partSlot E M).slots.H w d) := by
  have key : ∀ l : List Region, l = (if wordOf d (slotAddr E w) 8 = emptyWord then [] else (slotPlace d E w).blocks) → (∀ b ∈ l, 0 < b.2) ∧ List.Pairwise (fun a b ↦ a.2 ≠ b.2) l := by
    intro l hl
    split at hl
    · subst hl; exact ⟨fun _ h ↦ absurd h List.not_mem_nil, .nil⟩
    · subst hl; simp [Place.blocks]
  exact key _ rfl

/-- Two different blocks of a list of blocks that are apart. -/
theorem apart_mem {l : List Region} (h : l.Pairwise fun a b ↦ Apart a.1 a.2 b.1 b.2) {a b : Region} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hp := List.pairwise_iff_getElem.mp h
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact hp i j hi hj hij
  · exact absurd rfl hne
  · exact (hp j i hj hi hij).symm

section
variable [Host] {c : LCall} {lines lines' : Nat → BitVec 64 × Nat} {σc σ' : RtState} {st st1 : MachineState} {k kJ kL P pd S S' : Nat} {V : WitLayer.WitV} {rounds wt ob sb q : BitVec 64} {cs : List Claim}

/-- **The dispatch's end as the run's next cut.** -/
theorem PartEnd.cut (he : LEntry c) (N : Nums c P pd) (J : JobFile c) (H : At603 k c P pd rounds wt ob sb q lines σc st) (E : PartEnd k c (partE c rounds wt ob sb q) (partM c P pd V) σc lines st.data σ' lines' cs st1) :
    At741 k c P pd V rounds wt ob sb q lines' σ' cs st1 := by
  have hr := H.at_.run
  have hK := partFit J
  have hqb : (q, 128 * c.X.T) ∈ (q, 128 * c.X.T) :: blG c P rounds wt ob sb := List.mem_cons_self ..
  have hS := E.slots
  have hLA := E.site.rt.2.1
  have hap : ∀ a ∈ σ'.live, ∀ b ∈ σ'.live, a ≠ b → Apart a.1 a.2 b.1 b.2 := fun a ha b hb hne ↦ apart_mem hLA.2.1 ha hb hne
  have hnotIn : ∀ {a b : Region} {x : BitVec 64}, a ∈ σ'.live → b ∈ σ'.live → a ≠ b → InRange a.1 a.2 x → ¬InRange b.1 b.2 x := fun {a b x} ha hb hne h1 h2 ↦
    ProverX64V3Clmul.Runtime.not_inRange_of_apart (hap b hb a ha (Ne.symm hne)) (hLA.2.2 b hb).2.1 (hLA.2.2 a ha).2.1 h1 h2
  have hmem : ∀ {b}, b ∈ slotB (partE c rounds wt ob sb q) (partM c P pd V) c.X.T st1.data.dmem → ∃ w < c.X.T, b ∈ (partSlot (partE c rounds wt ob sb q) (partM c P pd V)).slots.H w st1.data.dmem := fun hb ↦ by
    obtain ⟨w, hw, hb⟩ := List.mem_flatMap.mp hb
    exact ⟨w, List.mem_range.mp hw, hb⟩
  have hRB : ∀ {x}, RtMem σc c.X.T lines st.data.dmem x → Born σc st.data.dmem x ∨ LineB c lines x := fun hx ↦ hx.elim (fun h ↦ .inl (.inl h)) fun hx ↦ hx.elim (fun h ↦ .inl (.inr h)) .inr
  have hBf : ∀ x, InRange q (128 * c.X.T) x → InRegions ((q, 128 * c.X.T) :: blG c P rounds wt ob sb) x := fun x hx ↦ ⟨_, hqb, hx⟩
  obtain ⟨R, K⟩ := hr.site (nb := slotB (partE c rounds wt ob sb q) (partM c P pd V) c.X.T st1.data.dmem) hK he J.free H.at_.rsp H.at_.df E.rbp E.site hBf E.keep
    (fun b hb ↦ or_iff_not_imp_left.mpr fun hn x hx ↦ hRB (E.born b hb hn x hx))
    (fun b hb ↦ by
      obtain ⟨w, hw, hb⟩ := hmem hb
      obtain ⟨l1, l2⟩ := hS.live w hw b hb
      refine ⟨l1, slot_sizes.1 b hb, fun x hx ↦ ⟨hRB (l2 x hx), fun ⟨i, hi, hl⟩ ↦ ?_⟩⟩
      have hp : 0 < (lines' i).2 := by
        by_contra h0
        have h0 : (lines' i).2 = 0 := by omega
        unfold lineBlock InRange at hl
        simp [h0] at hl
      have ht := (hS.apart w hw b hb).2 i hi
      exact hnotIn l1 ((E.site.tls i hi).2.1 hp) (fun e ↦ ht (mem_lineTok.mpr ⟨e, hp⟩)) hx hl)
    (by
      refine List.pairwise_flatMap.mpr ⟨fun w hw ↦ ?_, List.pairwise_lt_range.imp_of_mem fun {w w'} hw hw' hlt a ha b hb ↦ ?_⟩
      · have hw := List.mem_range.mp hw
        exact (slot_sizes (w := w)).2.imp_of_mem fun {a b} ha hb hne ↦ hap a (hS.live w hw a ha).1 b (hS.live w hw b hb).1 fun e ↦ hne (by rw [e])
      · have hw := List.mem_range.mp hw
        have hw' := List.mem_range.mp hw'
        exact hap a (hS.live w hw a ha).1 b (hS.live w' hw' b hb).1 fun e ↦ (hS.apart w hw a ha).1 w' hw' (by omega) (e ▸ hb))
  have hq272 : BitVec.ofNat 64 (wordOf st.data.dmem (c.l + BitVec.ofNat 64 272) 8) = q := by
    rw [(H.words (272, q) (by simp [Wsl])).2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hLS : ∀ x, LineB c lines x → c.X.Shared lines st.data.dmem x := fun x hx ↦ Disp.shared_iff.mpr (.inr hx)
  refine ⟨⟨⟨E.site.rsp, E.rbp.trans H.at_.rbp, E.site.df, saved_keep' he hr H.at_.saved K fun x hx ↦ .inl fun hs ↦ ?_, R⟩, E.pc⟩, fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact E.it, FWs.keep (ws := Wsl c c.X.T q ++ (Wjob c c.X.T ob sb ++ (W471 c P rounds wt ob).drop 1)) (fun p hp ↦ H.words p ?_) K (offW_of (by rfl)), H.data.same fun b hb x hx ↦ (K.keep x ?_).1, ?_, hS.after, E.r12.trans hq272, E.r14.trans H.r14⟩
  · rcases hx with hx | hx | hx
    · exact hr.stackX x (.inl hs) (hLS x hx)
    · exact hr.stackX x (.inl hs) (.inl hx)
    · exact (hr.block_off he hqb hx).1 hs
  · exact (List.mem_append.mp hp).elim (List.mem_append_left _) fun hp ↦ List.mem_append_right _ ((List.mem_append.mp hp).elim (List.mem_append_left _) fun hp ↦ List.mem_append_right _ (List.mem_of_mem_drop hp))
  · have hb' := List.mem_cons_of_mem (q, 128 * c.X.T) hb
    have ho := hr.live_off (hr.blocks b hb').1 hx
    have hm : (st.data.dmem.get? x).isSome := Option.isSome_iff_ne_none.mpr fun e ↦ ho (.inr (by rw [e]; rfl))
    refine ⟨⟨hm, fun h ↦ ho (.inl h), fun h ↦ (hr.block_off he hb' hx).1 (he.stk_ret h)⟩, fun h ↦ (hr.blOff b hb' x hx).1 (hLS x h), fun h ↦ ?_⟩
    rcases h with h | h
    · exact (hr.blOff b hb' x hx).1 (.inl h)
    · exact hr.head_off he hb hx h
  · have := hS.tiles
    rwa [partM_tasks N.low] at this

/-- **The dispatch of `pack_products_buckets`**, `603` to `741`: a stop at a refused `calloc` of the closure, or the workers' sums. -/
theorem part_run (hp : Placed Rows.layerCode k) (he : LEntry c) (N : Nums c P pd) (J : JobFile c) (L : JobLib c kJ kL S S') (W : WitM c P V) (H : At603 k c P pd rounds wt ob sb q lines σc st) :
    Eventually (step1 Host.exe) (fun s ↦ ClaimNull (partCalls kJ) s ∨ ∃ σ' lines' cs, At741 k c P pd V rounds wt ob sb q lines' σ' cs s) st := by
  have hk := H.head he N J
  refine (head_ends partH hp hk).bind fun s1 h1 ↦ Eventually.mono (p := fun s ↦ ClaimNull (partCalls kJ) s ∨ ∃ σ' lines' cs, PartEnd k c (partE c rounds wt ob sb q) (partM c P pd V) σc lines st.data σ' lines' cs s) ?_
    fun _ h ↦ h.imp_right fun ⟨σ', lines', cs, E⟩ ↦ ⟨σ', lines', cs, E.cut he N J H⟩
  rcases h1 with ⟨h1, h2⟩ | h1
  · have hpos := held_pos N.written (Nat.pow_pos (show 0 < 2 by decide) (n := P - 5))
    have htk : c.tk P = 2 * heldOf c.w.written (2 ^ (P - 5)) := rfl
    have hT64 : c.X.T < 2 ^ 64 := by
      have := (H.at_.run.block_reg he (List.mem_cons_self ..)).2.2.1
      unfold NoWrap at this
      simp only at this
      omega
    refine part_inl hp he N J L W H (fun hT ↦ ?_) h1
    rw [show c.dc.X.T = c.X.T from rfl, Nat.mod_eq_of_lt hT64] at h2
    omega
  · exact part_pool hp he N J L W H h1.T2 h1

end

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.part_run
