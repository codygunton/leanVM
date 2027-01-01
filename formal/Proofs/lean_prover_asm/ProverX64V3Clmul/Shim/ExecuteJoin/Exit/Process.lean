import ProverX64V3Clmul.Shim.ExecuteJoin.Exit.Kit
import ProverX64V3Clmul.Execute.ExecOnce.LateProve
import ProverAsm.Heavy

/-!
# What the process keeps over the entry's own code (x86-64)

- `Steady`: a byte of the program at the entry that no earlier call keeps. It stays the program's, and `cpu::execute::execute` changes only those in its slot and stack (`After.steady`);
- `After`: the state after `cpu::execute::execute`. `After.kept`: what the process keeps there;
- `returned`: from such a state, a run that writes only the call's objects and gives back blocks that the call made ends as `Returned` says.
-/

namespace ProverX64V3Clmul.Shim.ExecuteExit

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.TranscriptTier (InRegions Region)
open ProverX64V3Clmul.Execute.ExecOnce (execImage execOnly KeptByte KeptState CallerKeeps)
open ProverX64V3Clmul.Hints (GPowHdr TableMem)
open ProverX64V3Clmul.KeccakGkr (InBlocks eraseAll mem_eraseAll)
open ProverX64V3Clmul.Shim.ExecuteJoin (Call Free Returned AtExecute shared vocab)
open ProverX64V3Clmul.Shim.StartK (startWrites keysCell)

section
variable [Host] {c : Call} {q : BitVec 64}

/-- **A byte of the program at the entry that no earlier call keeps.** -/
def Steady (c : Call) (q : BitVec 64) : Prop := (c.m.dmem.get? q).isSome ∧ ¬ c.σ.own q ∧ ¬ HeldMem c.σ (sharedMem c.tb c.M c.t) q

/-- The image with the thread's words. -/
abbrev imgAll (c : Call) : List Region := (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb

omit [Host] in
theorem held_mono {σ : RtState} {H H' : BitVec 64 → Prop} (h : ∀ q, H q → H' q) (hq : HeldMem σ H q) : HeldMem σ H' q :=
  hq.imp (h q) fun ⟨b, hb, ⟨p, hp, hx⟩, hq⟩ ↦ ⟨b, hb, ⟨p, h p hp, hx⟩, hq⟩

theorem shared_of {tb : BitVec 64} {M : BitVec 64 → Prop} {t : Option GPowHdr} : ∀ q, M q ∨ TableMem t q → sharedMem tb M t q := fun _ h ↦ h.imp_left .inl

theorem free_steady (h : Free c q) : ¬ Steady c q := fun ⟨h1, h2, h3⟩ ↦ by
  rcases h with h | h | h
  · exact h2 h
  · exact isNone_not_some h h1
  · exact h3 (held_mono shared_of h)

theorem stat_img {tb : BitVec 64} (h : StatByte tb q) : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q := by
  obtain ⟨r, hm, hx⟩ := stat_image h
  refine ⟨r, ?_, hx⟩
  rw [List.append_assoc]
  exact List.mem_append_right _ hm

/-- A byte of the image is fixed, or a static or a word of the thread. -/
theorem img_cases {tb : BitVec 64} (h : InRegions ((proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tb) q) : InRegions proveImageAll.fixed q ∨ InRegions (proveImageAll.writable ++ proveImageAll.cells tb) q := by
  obtain ⟨r, hm, hx⟩ := h
  rw [List.append_assoc] at hm
  exact (List.mem_append.mp hm).imp (fun h ↦ ⟨r, h, hx⟩) fun h ↦ ⟨r, h, hx⟩

/-- **The call's objects are steady.** -/
theorem call_steady (hc : c.Legal) (hq : CallByte c.n 8 c.R c.buf c.cap c.m q) (hm : (c.m.dmem.get? q).isSome) (ho : ¬ c.σ.own q) : Steady c q := by
  have hk := hc.apart q hq
  refine ⟨hm, ho, ?_⟩
  rintro (h | ⟨b, hb, ⟨p, hp, hx⟩, hin⟩)
  · rcases h with (h | h) | h
    · exact hk (.inl (.inl (.inl h)))
    · exact hk (.inr (stat_img h))
    · exact hk (.inl (.inl (.inr h)))
  · rcases hp with (h | h) | h
    · exact hk (.inl (.inr ⟨b, hb, ⟨p, .inl h, hx⟩, hin⟩))
    · obtain ⟨r, hr, hr'⟩ := stat_img h
      exact ((hc.kept.image r hr).2 p hr').2 b hb hx
    · exact hk (.inl (.inr ⟨b, hb, ⟨p, .inr h, hx⟩, hin⟩))

omit [Host] in
theorem obj_call (h : Obj c q) : CallByte c.n 8 c.R c.buf c.cap c.m q := by
  rcases h with h | h | h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

omit [Host] in
/-- The bytes of a word in memory are data memory. -/
theorem natAt_isSome {R : BitVec 64 → Prop} {d : DataMem} {a : BitVec 64} {v : Nat} (h : NatAt R d a 8 v) {i : Nat} (hi : i < 8) : (d.get? (a + BitVec.ofNat 64 i)).isSome := by
  have hl : i < (leBytes 8 v).length := by simpa [leBytes] using hi
  rw [h.2.1 i hl]
  rfl

/-- The output's 32 bytes are data memory. -/
theorem out_isSome (hc : c.Legal) (h : InRange (reg c.m .rsi) 32 q) : (c.m.dmem.get? q).isSome := by
  obtain ⟨-, -, h3, h4, -⟩ := hc.output
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
  have split : ∀ o, o ≤ i → c.m.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 i) = c.m.dmem.get? (reg c.m .rsi + BitVec.ofNat 64 o + BitVec.ofNat 64 (i - o)) := fun o ho ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add, Nat.add_sub_cancel' ho]
  by_cases h1 : i < 8
  · rw [split 0 (Nat.zero_le _)]
    exact natAt_isSome (h3.2 0 (by simp)) (by omega)
  by_cases h2 : i < 16
  · rw [split 8 (by omega)]
    exact natAt_isSome (h3.2 1 (by simp)) (by omega)
  · rw [split 16 (by omega)]
    exact h4 _ (by omega)

theorem obj_steady (hc : c.Legal) (h : Obj c q) : Steady c q := by
  have h5 := hc.output.2.2.2.2
  refine call_steady hc (obj_call h) ?_ ?_
  · rcases h with h | h | h
    · exact mapped_of_scratchRet hc.run.1 h
    · exact out_isSome hc h
    · have h0 : c.cap ≠ 0 := fun h0 ↦ by rw [h0] at h; exact absurd h (Nat.not_lt_zero _)
      exact BarFix.mapped (h5 h0).2.2.1 h
  · rcases h with h | h | h
    · exact hc.run.2.2.2.1 q h
    · exact (hc.out q h).2.2
    · exact (hc.buffer q h).2

/-- The names of the shared memory hold at the entry. -/
theorem entry_vocab (hc : c.Legal) : (readyVocab c.tb c.cell c.off c.σ c.m).Sh.At c.σ c.m.dmem (sharedMem c.tb c.M c.t) :=
  readyVocab_entry hc.image { hc.kept.ready with table := hc.kept.table, tableApart := hc.kept.tableApart } hc.kept.safe hc.kept.map hc.run.2.2.1 hc.run.2.2.2.2.1 rfl

/-- A static or a word of the thread is shared at the entry. -/
theorem img_shared (hc : c.Legal) (h : InRegions (proveImageAll.writable ++ proveImageAll.cells c.tb) q) : sharedMem c.tb c.M c.t q :=
  image_shared hc.image.loader.scratch (entry_vocab hc) h

/-! ## At the call of `cpu::execute::execute` -/

variable {k : Nat} {σ : RtState} {M : BitVec 64 → Prop} {t : Option GPowHdr} {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m2 : MachineData}

/-- **A block with a shared byte** is of memory that the runtime can hand out. -/
theorem block_free (A : AtExecute c k σ M t p bl m2) {b : HeapBlock} (hb : b ∈ σ.live) (hm : Meets (shared c M t) b) (hq : InRange b.1 b.2 q) : Free c q := by
  rcases A.kept.fresh b hb with h | h
  swap
  · exact h q hq
  by_cases hm' : Meets (fun p ↦ c.M p ∨ TableMem c.t p) b
  · exact .inr (.inr (.inr ⟨b, h, hm', hq⟩))
  obtain ⟨-, h2⟩ := A.kept.blocks b h hm'
  obtain ⟨p, hp, hx⟩ := hm
  rcases hp with (hp | hp) | hp
  · exact absurd (.inl (.inl (.inl hp))) (h2 p hx)
  · exact absurd (.inr (stat_img hp)) (h2 p hx)
  · exact absurd (.inl (.inl (.inr hp))) (h2 p hx)

/-- **A byte shared at the call** is shared at the entry, or the runtime could hand it out. -/
theorem held_back (hc : c.Legal) (A : AtExecute c k σ M t p bl m2) (h : HeldMem σ (shared c M t) q) : HeldMem c.σ (sharedMem c.tb c.M c.t) q ∨ Free c q := by
  rcases h with h | ⟨b, hb, hm, hq⟩
  swap
  · exact .inr (block_free A hb hm hq)
  have key : KeptByte σ c.tb M t q → HeldMem c.σ (sharedMem c.tb c.M c.t) q ∨ Free c q := fun hk ↦ by
    rcases A.kept.grow q hk with (h' | h') | h'
    · exact .inl (held_mono shared_of h')
    · rcases img_cases h' with h' | h'
      · exact absurd h' (A.memory.off q (.inr (.inl h)))
      · exact .inl (.inl (img_shared hc h'))
    · exact .inr h'
  rcases h with (h | h) | h
  · exact key (.inl (.inl (.inl h)))
  · exact .inl (.inl (.inl (.inr h)))
  · exact key (.inl (.inl (.inr h)))

/-- A byte that the run from the call can hand out could be handed out at the entry. -/
theorem source_free (A : AtExecute c k σ M t p bl m2) (h : Source σ m2 ((vocab c σ m2).frees σ m2.dmem (shared c M t)) q) : Free c q := by
  rcases h with h | h | ⟨b, ⟨hb, hm⟩, hq⟩
  · exact A.kept.own q h
  · by_contra hn
    have h1 : (c.m.dmem.get? q).isSome := Option.isSome_iff_ne_none.2 fun h ↦ hn (.inr (.inl (Option.isNone_iff_eq_none.2 h)))
    exact isNone_not_some h (A.mapped q h1 fun h ↦ hn (.inl h))
  · exact block_free A hb hm hq

/-- **A steady byte at the call.** -/
theorem steady_at (hc : c.Legal) (A : AtExecute c k σ M t p bl m2) (h : Steady c q) : (m2.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ HeldMem σ (shared c M t) q :=
  ⟨A.mapped q h.1 h.2.1, fun h' ↦ free_steady (A.kept.own q h') h, fun h' ↦ (held_back hc A h').elim h.2.2 fun h' ↦ free_steady h' h⟩

/-! ## After `cpu::execute::execute` -/

/-- **The state after `cpu::execute::execute`**: `d`, with the runtime at `σ'` and the shared memory `H'`. -/
structure After (c : Call) (k : Nat) (σ : RtState) (M : BitVec 64 → Prop) (t : Option GPowHdr) (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m2 : MachineData) (σ' : RtState) (H' : BitVec 64 → Prop) (d : MachineData) : Prop where
  legal : c.Legal
  at_ : AtExecute c k σ M t p bl m2
  step : SharedStep (vocab c σ m2) c.rt c.S σ σ' (shared c M t) H' (InRange (reg m2 .rdi) 296) ((vocab c σ m2).frees σ m2.dmem (shared c M t)) m2 d

section
variable {σ' : RtState} {H' : BitVec 64 → Prop} {d : MachineData}

theorem After.rt (B : After c k σ M t p bl m2 σ' H' d) : RtAt c.rt σ' d.dmem := ⟨B.step.post.2.1, B.step.post.2.2.1, B.step.post.2.2.2.2.2⟩

/-- **A byte that the call neither owns, shares nor writes** is as before it. -/
theorem After.same (B : After c k σ M t p bl m2 σ' H' d) (h1 : (m2.dmem.get? q).isSome) (h2 : ¬ σ.own q) (h3 : ¬ HeldMem σ (shared c M t) q) :
    (d.dmem.get? q).isSome ∧ (¬ scratch m2 c.S q → ¬ InRange (reg m2 .rdi) 296 q → d.dmem.get? q = m2.dmem.get? q) := by
  have hf : ¬ ∃ b, (vocab c σ m2).frees σ m2.dmem (shared c M t) b ∧ InRange b.1 b.2 q := fun ⟨b, ⟨hb, hm⟩, hq⟩ ↦ h3 (.inr ⟨b, hb, hm, hq⟩)
  refine ⟨B.step.post.mapped h1 h2 hf, fun h4 h5 ↦ B.step.post.2.2.2.1 q ?_⟩
  rintro (h | h | (h | h | h) | h)
  · exact h2 h
  · exact h4 h
  · exact h5 h
  · exact h3 h
  · exact hf h
  · exact isNone_not_some h h1

/-- **A steady byte after the call.** -/
theorem After.steady (B : After c k σ M t p bl m2 σ' H' d) (h : Steady c q) : (d.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ (¬ scratch m2 c.S q → ¬ InRange (reg m2 .rdi) 296 q → d.dmem.get? q = m2.dmem.get? q) := by
  obtain ⟨h1, h2, h3⟩ := steady_at B.legal B.at_ h
  obtain ⟨h4, h5⟩ := B.same h1 h2 h3
  exact ⟨h4, fun h' ↦ free_steady (source_free B.at_ (B.step.own q h')) h, h5⟩

/-- **A live block with no shared byte** after the call. -/
theorem After.block (B : After c k σ M t p bl m2 σ' H' d) {b : HeapBlock} (hb : b ∈ σ.live) (hm : ¬ Meets (shared c M t) b) : b ∈ σ'.live ∧ ∀ q, InRange b.1 b.2 q → d.dmem.get? q = m2.dmem.get? q := by
  refine ⟨B.step.keeps b hb fun h ↦ hm h.2, fun q hq ↦ ?_⟩
  have hla := B.at_.memory.image
  have hL : LiveApart σ m2.dmem := B.at_.kept.run.2.1
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
  have hL' := B.at_.memory.live
  refine (B.same ((hL.2.2 b hb).1 i hi) (hL.1 b hb i hi) (free_off hL hb hm hq)).2 (fun h ↦ hL' _ (.inl ?_) b hb hq) fun h ↦ hL' _ (.inr ⟨_, List.mem_cons_self, h⟩) b hb hq
  exact LibcWitness.scratch_scratchRet h

/-- A byte of the executor's own read-only objects, at the call. -/
theorem roE (h : InRegions execOnly.readOnly q) : InRegions execImage.fixed q := by
  obtain ⟨r, hr, hx⟩ := h
  refine ⟨r, ?_, hx⟩
  simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr ⊢
  tauto

/-- **The fixed bytes of the image and the executor's objects** after the call: data memory, as before it, and nothing of the runtime's, shared or in a block. -/
theorem After.fixed (B : After c k σ M t p bl m2 σ' H' d) (hq : InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q) :
    (d.dmem.get? q).isSome ∧ d.dmem.get? q = m2.dmem.get? q ∧ ¬ HeldMem σ (shared c M t) q ∧ ¬ SrcByte σ m2 q := by
  have hs : ¬ SrcByte σ m2 q ∧ ¬ HeldMem σ (shared c M t) q ∧ ¬ scratch m2 c.S q ∧ ¬ InRange (reg m2 .rdi) 296 q := by
    rcases hq with hq | hq
    · have hoff := fun h ↦ B.at_.memory.off q h hq
      obtain ⟨r, hr, hx⟩ := hq
      obtain ⟨g1, g2⟩ := (B.at_.memory.image.held.held r (List.mem_append_left _ hr))
      refine ⟨?_, fun h ↦ hoff (.inr h), fun h ↦ hoff (.inl (.inl (LibcWitness.scratch_scratchRet h))), fun h ↦ hoff (.inl (.inr ⟨_, List.mem_cons_self, h⟩))⟩
      rintro (h | h | ⟨b, hb, h⟩)
      · exact (g2 q hx).1 h
      · exact isNone_not_some h (BarFix.mapped g1 hx)
      · exact (g2 q hx).2.1 b hb h
    · have hoff := B.at_.loaded.off q (roE hq)
      exact ⟨fun h ↦ hoff h.heap, fun h ↦ hoff (.inr (.inr (.inr (.inr h)))), fun h ↦ hoff (.inr (.inr (.inr (.inl (.inl (LibcWitness.scratch_scratchRet h)))))),
        fun h ↦ hoff (.inr (.inr (.inr (.inl (.inr ⟨_, List.mem_cons_self, h⟩)))))⟩
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hm : (m2.dmem.get? q).isSome := Option.isSome_iff_ne_none.2 fun h ↦ h1 (.inr (.inl (Option.isNone_iff_eq_none.2 h)))
  obtain ⟨h5, h6⟩ := B.same hm (fun h ↦ h1 (.inl h)) h2
  exact ⟨h5, h6 h3 h4, h2, h1⟩

/-- Where the runtime's and the shared memory after the call come from. -/
theorem After.back (B : After c k σ M t p bl m2 σ' H' d) (h : σ'.own q ∨ HeldMem σ' H' q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q) : SrcByte σ m2 q ∨ HeldMem σ (shared c M t) q := by
  have src : Source σ m2 ((vocab c σ m2).frees σ m2.dmem (shared c M t)) q → SrcByte σ m2 q := fun h ↦ h.imp_right fun h ↦ h.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, hb.1, h⟩
  rcases h with h | h | ⟨b, hb, h⟩
  · exact .inl (src (B.step.own q h))
  · exact (B.step.grow q h).elim .inr fun h ↦ .inl (src h)
  · rcases B.step.live b hb with h' | h'
    · exact .inl (.inr (.inr ⟨b, h', h⟩))
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
      exact .inl (src (h' i hi))

/-- **A block that had no shared byte at the call** has none after it. -/
theorem After.clean (B : After c k σ M t p bl m2 σ' H' d) {b : HeapBlock} (hb : b ∈ σ.live) (hm : ¬ Meets (shared c M t) b) : ¬ Meets H' b := fun ⟨p, hp, hx⟩ ↦ by
  have hL : LiveApart σ m2.dmem := B.at_.kept.run.2.1
  rcases B.step.grow p (.inl hp) with h | h | h | ⟨b', hb', h⟩
  · exact free_off hL hb hm hx h
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hx
    exact hL.1 b hb i hi h
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hx
    exact isNone_not_some h ((hL.2.2 b hb).1 i hi)
  · exact hm (ProverAsm.Runtime.liveApart_eq hL hb'.1 hb h hx ▸ hb'.2)

/-- **The process after the call.** Its kept memory is shared memory of the call. -/
theorem After.kept (B : After c k σ M t p bl m2 σ' H' d) : ∃ M' t', ExecuteJoin.Kept c σ' M' t' d ∧ ∀ p, M' p ∨ TableMem t' p → H' p := by
  have hc := B.legal
  have A := B.at_
  have S := B.step
  have hpath := hc.execLink.path
  have I := A.memory.image
  have foff : ∀ {q}, InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q → ¬ (σ'.own q ∨ HeldMem σ' H' q ∨ ∃ b ∈ σ'.live, InRange b.1 b.2 q) := fun hq h ↦ by
    obtain ⟨-, -, h3, h4⟩ := B.fixed hq
    exact (B.back h).elim h4 h3
  have hR : (readyVocab c.tb (c.tb + addrOf workerIdDtpoffLabel) c.off σ m2).Sh.At σ' d.dmem H' := S.state.1
  obtain ⟨M2, t2, hv, hH⟩ := vocab_iff.1 hR
  have inH : ∀ {q}, (M2 q ∨ StatByte c.tb q) ∨ TableMem t2 q → H' q := fun h ↦ (hH _).2 h
  have scr := I.loader.scratch
  have hL : LiveApart σ m2.dmem := A.kept.run.2.1
  have image : ∀ r' ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells c.tb, ∀ q, InRange r'.1 r'.2 q →
      (d.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun r' hr q hx ↦ by
    rcases img_cases ⟨r', hr, hx⟩ with hf | hw
    · exact ⟨(B.fixed (.inl hf)).1, fun h ↦ foff (.inl hf) (.inl h), fun b hb h ↦ foff (.inl hf) (.inr (.inr ⟨b, hb, h⟩))⟩
    have hh := (readyVocab c.tb (c.tb + addrOf workerIdDtpoffLabel) c.off σ m2).Sh.off hR q (image_shared scr hR hw)
    refine ⟨hh.1, hh.2.1, fun b hb h ↦ ?_⟩
    obtain ⟨g1, -⟩ := writable_facts I hw
    have g3 : ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q := by
      obtain ⟨r, hr, hx⟩ := hw
      rcases List.mem_append.mp hr with hr | hr
      · exact ((I.held.held r (List.mem_append_right _ hr)).2 q hx).2.1
      · exact ((I.held.cells r hr).2 q hx).2.1
    rcases S.live b hb with h' | h'
    · exact g3 b h' h
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists h
      rcases h' i hi with h' | h' | ⟨b', hb', h'⟩
      · exact g1.2.1 h'
      · exact isNone_not_some h' g1.1
      · exact g3 b' hb'.1 h'
  have himg : ∀ r' ∈ imageList c.tb, ∀ q, InRange r'.1 r'.2 q → ∀ b ∈ σ'.live, ¬ InRange b.1 b.2 q := fun r' hr q hx ↦ (image r' hr q hx).2.2
  have hkey : ∀ q, OwnThread c.tb (c.tb + addrOf workerIdDtpoffLabel) c.off q → ¬ InRange (keysCell c.tb) 24 q := fun q hq hk ↦
    own_off_written I scr hq ⟨(keysCell c.tb, 24), by simp [startWrites, ProverX64V3Clmul.Shim.StartK.keysRegions], hk⟩
  have ready := hv.ready.trim (I.imageLink hpath) scr himg (hv.ready.workersOff fun q hq hx ↦ hv.apart q (.inl hq) (.inl hx)) hkey
  have nM : ∀ {q}, M2 q → ¬ (InRegions proveImageAll.fixed q ∨ InRegions execOnly.readOnly q) := fun hq hf ↦ foff hf (.inr (.inl (.inl (inH (.inl (.inl hq))))))
  have hK : KeptState σ' c.tb c.off (fun q ↦ (M2 q ∧ ¬ InRegions proveImageAll.writable q) ∧ ¬ InRange (keysCell c.tb) 24 q) t2 d := {
    ready := ready
    safe := fun p hp ↦ ⟨(hv.off p (.inl hp.1.1)).2.1, (hv.off p (.inl hp.1.1)).2.2, fun ⟨r', hr, hx⟩ ↦ (List.mem_append.1 hr).elim (fun hr ↦ nM hp.1.1 (.inl ⟨r', hr, hx⟩))
      fun hr ↦ hp.1.2 ⟨r', hr, hx⟩⟩
    map := fun p hp ↦ (hv.off p (.inl hp.1.1)).1
    image := fun r' hr ↦ ⟨fun i hi ↦ (image r' hr _ (inRange_offset hi)).1, fun q hx ↦ (image r' hr q hx).2⟩
    hole := fun q hq ↦ S.hole q hq (A.memory.hole q hq)
    file := I.file.of_same fun r' hr q hq ↦ (B.fixed (.inl ⟨r', hr, hq⟩)).2.1
    loader := I.loader.of_same fun r' hr q hq ↦ (B.fixed (.inl ⟨r', hr, hq⟩)).2.1
    execFile := A.kept.state.execFile.of_same fun r' hr q hq ↦ (B.fixed (.inr ⟨r', by
      simpa only [Image.fixed, Image.loaderWords, ProverX64V3Clmul.Execute.ExecOnce.execOnly_objects.got, ProverX64V3Clmul.Execute.ExecOnce.execOnly_objects.weak, ProverX64V3Clmul.Execute.ExecOnce.execOnly_objects.tls, List.map_nil, List.append_nil] using hr, hq⟩)).2.1
    table := hv.table
    tableApart := fun p hp ↦ hv.apart p (.inl hp.1.1)
    keys := fun p hp ↦ hp.2
    objects := ⟨fun q hq hX ↦ nM hq.1.1 (.inr hX), fun q hq hX ↦ by
      rcases hq with hq | hq | hq
      · exact foff (.inr hX) (.inl hq)
      · exact isNone_not_some hq (B.fixed (.inr hX)).1
      · exact foff (.inr hX) (.inr (.inr hq))⟩ }
  have sf : ∀ {q}, Source σ m2 ((vocab c σ m2).frees σ m2.dmem (shared c M t)) q → Free c q := fun h ↦ source_free A h
  have sub : ∀ p, ((M2 p ∧ ¬ InRegions proveImageAll.writable p) ∧ ¬ InRange (keysCell c.tb) 24 p) ∨ TableMem t2 p → H' p := fun p hp ↦ inH (hp.imp (fun h ↦ .inl h.1.1) id)
  refine ⟨_, t2, ⟨B.rt, hK, fun q h ↦ sf (S.own q h), fun b hb hm ↦ ?_, fun b hb ↦ ?_, fun q hq ↦ ?_⟩, sub⟩
  · obtain ⟨g1, g2⟩ := A.kept.blocks b hb hm
    have hm2 : ¬ Meets (shared c M t) b := fun ⟨p, hp, hx⟩ ↦ g2 p hx (by
      rcases hp with (hp | hp) | hp
      · exact .inl (.inl (.inl hp))
      · exact .inr (stat_img hp)
      · exact .inl (.inl (.inr hp)))
    obtain ⟨g3, -⟩ := B.block g1 hm2
    refine ⟨g3, hK.off_block B.rt.2.1 g3 fun ⟨p, hp, hx⟩ ↦ ?_⟩
    exact B.clean g1 hm2 ⟨p, sub p hp, hx⟩
  · rcases S.live b hb with h | h
    · exact A.kept.fresh b h
    · refine .inr fun q hq ↦ ?_
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Runtime.range_exists hq
      exact sf (h i hi)
  · rcases hq with hq | hq
    · have hq' : HeldMem σ' H' q := held_mono sub hq
      rcases S.grow q hq' with h | h
      · rcases h with h | ⟨b, hb, hm, h⟩
        · rcases h with (h | h) | h
          · exact A.kept.grow q (.inl (.inl (.inl h)))
          · exact .inl (.inr (stat_img h))
          · exact A.kept.grow q (.inl (.inl (.inr h)))
        · exact .inr (block_free A hb hm h)
      · exact .inr (sf h)
    · exact .inl (.inr hq)

end

end

end ProverX64V3Clmul.Shim.ExecuteExit
