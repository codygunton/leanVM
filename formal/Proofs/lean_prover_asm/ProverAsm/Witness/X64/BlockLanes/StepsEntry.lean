module

public import ProverAsm.Witness.X64.BlockLanes.Steps
public import ProverAsm.Witness.X64.BlockLanes.Walks
public import ProverAsm.Witness.X64.Tramp.Round.Spec
public meta import ProverAsm.Witness.X64.BlockLanes.Walks

/-!
# `block_lanes_into`'s body: from the entry to the frame

`entry_at`: the entry is at the cut `entry`. `to_c10`: the prologue's walk reaches `c10`, the frame
aligned.
-/

namespace ProverAsm.Witness.X64.BlockLanes.Into

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.KeccakGkr.WitnessBlockLanesInto
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Witness.X64.Tramp.Run (apart_of_ne byteOf_eq inRange_add)

-- One declaration at a time, to bound the memory of this module's kernel checks.
set_option Elab.async false

@[expose] public section

/-! ## The entry -/

theorem entry_rs (t : Bool) : (entry t).rs = [(17, 56), (5, 24), (3, 24), (18, 8), (19, 8), (20, 8)] := rfl

section
variable [Host] {k : Nat} {x : Ctx}

/-- The entry's regions. -/
theorem entry_regions {g : Nat → BitVec 64} {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat}
    (h : ((entry x.tag).envAt k g d).regions[r]? = some (b, n)) :
    (r = 0 ∧ b = g 17 ∧ n = 56) ∨ (r = 1 ∧ b = g 5 ∧ n = 24) ∨ (r = 2 ∧ b = g 3 ∧ n = 24) ∨
      (r = 3 ∧ b = g 18 ∧ n = 8) ∨ (r = 4 ∧ b = g 19 ∧ n = 8) ∨ (r = 5 ∧ b = g 20 ∧ n = 8) := by
  have h' : ((entry x.tag).rs[r]?).map (fun p ↦ (g p.1, p.2)) = some (b, n) := by
    rw [← Cut.regions_get]; exact h
  rw [entry_rs] at h'
  match r, h' with
  | 0, h' => simp at h'; exact .inl ⟨rfl, h'.1.symm, h'.2.symm⟩
  | 1, h' => simp at h'; exact .inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)
  | 2, h' => simp at h'; exact .inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))
  | 3, h' => simp at h'; exact .inr (.inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩)))
  | 4, h' => simp at h'; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, h'.1.symm, h'.2.symm⟩))))
  | 5, h' => simp at h'; exact .inr (.inr (.inr (.inr (.inr ⟨rfl, h'.1.symm, h'.2.symm⟩))))
  | r + 6, h' => simp at h'

theorem g0_17 : g0 x 17 = x.rsp0 - 48#64 := by
  show entryG _ _ _ 17 = _
  rw [entryG_low (by decide)]; rfl

theorem g0_5 : g0 x 5 = x.res := by
  show entryG _ _ _ 5 = _
  rw [entryG_low (by decide)]; exact fixedG_reg x.m0 48 .rdi

theorem g0_3 : g0 x 3 = x.slot := by
  show entryG _ _ _ 3 = _
  rw [entryG_low (by decide)]; exact fixedG_reg x.m0 48 .rdx

theorem g0_18 : g0 x 18 = gotAddr "malloc" := by
  show entryG _ _ _ 18 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_19 : g0 x 19 = gotAddr "calloc" := by
  show entryG _ _ _ 19 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem g0_20 : g0 x 20 = gotAddr "free" := by
  show entryG _ _ _ 20 = _
  unfold entryG; rw [dite_eq_left ⟨by decide, by decide⟩]; rfl

theorem entry_wf (hx : Ok x) : ((entry x.tag).envAt k (g0 x) x.m0).WFRo := by
  have hs := hx.stack
  have hb := hx.big
  unfold StackOk at hs
  have push : ∀ i < 56, scratchRet x.m0 x.S (g0 x 17 + BitVec.ofNat 64 i) := fun i hi ↦ by
    rw [g0_17]; exact hx.pushByte hi
  have aR := hx.argOff res_mem
  have aS := hx.argOff slot_mem
  have got : ∀ {l : Label}, l ∈ runtimeSyms → ∀ {j b}, b = gotAddr l → ∀ i < 56, j < 8 →
      g0 x 17 + BitVec.ofNat 64 i ≠ b + BitVec.ofNat 64 j := fun hl j b hb i hi hj e ↦
    hx.gotOffStack hl hj (push i hi) (by rw [← hb]; exact e)
  refine ⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩
  · rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
        ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · rw [g0_17]; simp only [Ctx.rsp0] at *; bv_omega
    · rw [g0_5]; exact aR.1
    · rw [g0_3]; exact aS.1
    · rw [g0_18]; exact (hx.rtAt.2.2.1 _ malloc_mem).2.1
    · rw [g0_19]; exact (hx.rtAt.2.2.1 _ calloc_mem).2.1
    · rw [g0_20]; exact (hx.rtAt.2.2.1 _ free_mem).2.1
  · show (x.m0.dmem.get? _).isSome
    rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
        ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hx.stackMapped (push i hi)
    · rw [g0_5]; exact hx.resMapped i hi
    · rw [g0_3]; exact hx.slotMapped i hi
    · rw [g0_18]; exact (hx.gotByte malloc_mem hi).1
    · rw [g0_19]; exact (hx.gotByte calloc_mem hi).1
    · rw [g0_20]; exact (hx.gotByte free_mem hi).1
  · have ro : ((entry x.tag).envAt k (g0 x) x.m0).roRegions = [2, 3, 4, 5] := rfl
    rw [ro] at hr
    rcases entry_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      rcases entry_regions h' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      first
      | exact absurd rfl hne
      | exact absurd (by decide) hr
      | refine apart_of_ne (by decide) (by decide) fun i hi j hj e ↦ ?_
    -- the pushes and the others
    · exact (aR.2 j hj).1 (by rw [← g0_5, ← e]; exact push i hi)
    · exact (aS.2 j hj).1 (by rw [← g0_3, ← e]; exact push i hi)
    · exact got malloc_mem g0_18 i hi hj e
    · exact got calloc_mem g0_19 i hi hj e
    · exact got free_mem g0_20 i hi hj e
    -- the result and the others
    · exact (aR.2 i hi).1 (by rw [← g0_5, e]; exact push j hj)
    · rw [g0_5, g0_3] at e
      exact ne_of_apart hx.resSlot aR.1 aS.1 hi hj e
    · exact (aR.2 i hi).2.2 _ malloc_mem j hj (by rw [← g0_5, ← g0_18]; exact e)
    · exact (aR.2 i hi).2.2 _ calloc_mem j hj (by rw [← g0_5, ← g0_19]; exact e)
    · exact (aR.2 i hi).2.2 _ free_mem j hj (by rw [← g0_5, ← g0_20]; exact e)

/-- **The entry's regions are apart from the outer memory.** -/
theorem entry_out (hx : Ok x) {r : Nat} {b : BitVec 64} {n : Nat}
    (h : ((entry x.tag).envAt k (g0 x) x.m0).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    ¬ x.Out (b + BitVec.ofNat 64 i) := by
  rcases entry_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ |
      ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
  · rw [g0_17]; exact hx.pushOut hi
  · rw [g0_5]; exact hx.argOut res_mem hi
  · rw [g0_3]; exact hx.argOut slot_mem hi
  · rw [g0_18]; exact (hx.gotByte malloc_mem hi).2.2.2
  · rw [g0_19]; exact (hx.gotByte calloc_mem hi).2.2.2
  · rw [g0_20]; exact (hx.gotByte free_mem hi).2.2.2

/-- The slot's tag word. -/
theorem Ok.slotByte (hx : Ok x) {i : Nat} (hi : i < 8) {env : Env} :
    x.m0.dmem.get? (x.slot + BitVec.ofNat 64 i) = some (Sym.byteOf ((tagS x.tag).eval env) i) := by
  have key : ∀ {n : Nat}, UsizeAt x.m0.dmem x.slot n →
      x.m0.dmem.get? (x.slot + BitVec.ofNat 64 i) = some (Sym.byteOf (BitVec.ofNat 64 n) i) :=
    fun {n} ⟨hn, hb⟩ ↦ by
      have hl : i < (LeanVM.Protocol.KeccakHash.wordBytes n.toUInt64).length := by
        simpa [LeanVM.Protocol.KeccakHash.wordBytes] using hi
      rw [hb i hl]
      exact (List.getElem?_eq_getElem hl).symm.trans (Tramp.Round.wordBytes_getElem? _ hi)
  have hsa := hx.slotAt
  unfold Ctx.tag
  cases h : x.sl with
  | none => rw [h] at hsa; exact key hsa
  | some b => rw [h] at hsa; exact key hsa.1

/-- **The entry** is at the cut `entry`. -/
theorem entry_at (hx : Ok x) :
    At2 k x.m0 48 x.Out (Hs x) (entry x.tag) (fun _ _ ↦ True) (g0 x) ⟨x.m0, Host.addrOf k⟩ (rtRel x.σ0.own) := by
  refine At2.toRel <| At2.entry2 (entry_wf hx) (fun w hw i hi ↦ ?_) (fun _ _ _ h _ hi ↦ entry_out (k := k) hx h hi)
    trivial
  rcases List.mem_append.mp hw with hw | hw
  · simp only [gotWords, List.mem_mapIdx] at hw
    obtain ⟨j, hj, rfl⟩ := hw
    have hj' : j < (gotLabs syms).length := by simpa [gotLabs] using hj
    have hb : ((entry x.tag).envAt k (g0 x) x.m0).base (1 + 2 + j) =
        (Kraken.Labels.label! (gotLabs syms)[j].1).toBitVec :=
      entry_label_base (fsz := 48) (rest := [(5, 24), (3, 24)]) (labs := gotLabs syms)
        (lw := gotWords 2 syms ++
          [⟨2, 0, 8, tagS x.tag⟩, ⟨2, 8, 8, .load 2 8 8⟩, ⟨2, 16, 8, .load 2 16 8⟩]) (ret := 0) (ro :=
              2 :: gotRo 2 syms.length)
        (bd := []) (m0 := x.m0) (k := k) hj'
    show x.m0.dmem.get? (((entry x.tag).envAt k (g0 x) x.m0).base (1 + 2 + j) + BitVec.ofNat 64 (0 + i)) = _
    rw [hb]
    simp only [Nat.zero_add, gotLabs, List.getElem_map]
    have hl := syms_mem (List.getElem_mem hj)
    rw [byteOf_eq]
    exact ProverAsm.Runtime.WordAt.byte (hx.rtAt.2.2.1 _ hl).1 (by simpa using hi)
  · have hb : ((entry x.tag).envAt k (g0 x) x.m0).base 2 = x.slot := by
      show ((((entry x.tag).regions (g0 x))[2]?).map (·.1)).getD 0 = _
      rw [Cut.regions_get, entry_rs]
      exact g0_3
    -- the slot's base and stride: a load's bytes are the memory's
    have ld : ∀ {o : Nat}, o + 8 ≤ 24 → i < 8 →
        x.m0.dmem.get? (((entry x.tag).envAt k (g0 x) x.m0).base 2 + BitVec.ofNat 64 (o + i)) =
          some (Sym.byteOf ((Sym.load 2 o 8).eval ((entry x.tag).envAt k (g0 x) x.m0)) i) := fun {o} ho hi8 ↦ by
      show _ = some (Sym.byteOf (((entry x.tag).envAt k (g0 x) x.m0).load 2 o 8) i)
      rw [byteOf_load hi8 (Nat.le_refl 8)]
      have hs := hx.slotMapped (o + i) (by omega)
      rw [← hb] at hs
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs
      show _ = some ((x.m0.dmem.get? _).getD 0)
      rw [hv]
      rfl
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · show x.m0.dmem.get? (((entry x.tag).envAt k (g0 x) x.m0).base 2 + BitVec.ofNat 64 (0 + i)) = _
      rw [hb, Nat.zero_add]
      exact hx.slotByte hi
    · exact ld (by decide) hi
    · exact ld (by decide) hi

/-- The frame's ghost at the edge to `c10`. -/
theorem g10_21 {d : MachineData} : gOf σ10 ((entry x.tag).envAt k (g0 x) d) 21 = x.fr - 8#64 := by
  show (Sym.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 1256)).eval
    ((entry x.tag).envAt k (g0 x) d) = _
  simp only [Sym.eval, BinOp.apply]
  rw [Env.base_eq (env := (entry x.tag).envAt k (g0 x) d) (b := g0 x 17) (n := 56) rfl, g0_17]
  simp only [Ctx.fr, low, ext, Width.bits, BitVec.setWidth_eq]
  rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.sub_sub]
  rfl

/-- **The prologue**: from the entry, the machine reaches `c10`, the frame aligned. -/
theorem to_c10 (hp : Placed code k) (hx : Ok x) :
    Eventually (step1 Host.exe)
      (fun st' ↦ ∃ g', At2 k x.m0 48 x.Out (Hs x) (c10 x.tag) (P10 x) g' st' (rtRel x.σ0.own)) ⟨x.m0, Host.addrOf k⟩ :=
          by
  have hA := entry_at (k := k) hx
  obtain ⟨S0, hw, chk_entry⟩ := walk_entry x.tag
  refine At2.walk hp hA (cuts := cuts) (jt := jt) hw ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  let env := (entry x.tag).envAt k (g0 x) x.m0
  have hk : Kept x.m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hW := hm.sameOutside_within hA.wf (lim := [(0, 0, 48)]) chk_entry.1
  have e21 : gOf σ10 env 21 = x.fr - 8#64 := g10_21
  have e17 : gOf σ10 env 17 = x.rsp0 - 48#64 := g0_17 (x := x)
  have e5 : gOf σ10 env 5 = x.res := g0_5 (x := x)
  have e3 : gOf σ10 env 3 = x.slot := g0_3 (x := x)
  have e18 : gOf σ10 env 18 = gotAddr "malloc" := g0_18 (x := x)
  have e19 : gOf σ10 env 19 = gotAddr "calloc" := g0_19 (x := x)
  have e20 : gOf σ10 env 20 = gotAddr "free" := g0_20 (x := x)
  have frameIn : ∀ i < 1256, scratchRet x.m0 x.S (x.fr - 8#64 + BitVec.ofNat 64 i) :=
    fun i hi ↦ (hx.frameByte hi).2.1
  have aR := hx.argOff res_mem
  have aS := hx.argOff slot_mem
  have gotF : ∀ {l : Label}, l ∈ runtimeSyms → Apart (x.fr - 8#64) 1256 (gotAddr l) 8 :=
    fun hl ↦ apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
      hx.gotOffStack hl hj (frameIn i hi) e
  refine .done _ ⟨_, hA.next hm hpc (B := c10 x.tag) (σ := σ10) (p := 6) (lim := [(0, 0, 48)])
    chk_entry.2 ?_ (fun q hq ↦ by cases hq) (frameAlign_ok hx rfl rfl e21)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) rfl (fun _ h ↦ h)) ?_⟩
  · intro r hr b n hb
    rcases regions_rs rfl hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
        ⟨rfl, -⟩ | ⟨rfl, rfl, rfl⟩
    iterate 6 exact absurd hr (by decide)
    rw [e21]
    refine ⟨fun i hi ↦ hk _ (hx.stackMapped (frameIn i hi)), hx.frameNoWrap,
      fun r2 b2 n2 hne hb2 _ ↦ ?_, fun _ i hi ho ↦ ?_, fun h ↦ by cases h⟩
    · rcases regions_rs rfl hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, -⟩
      · rw [e17]; exact hx.frameApartPush
      · rw [e5]
        exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
          (aR.2 j hj).1 (e ▸ frameIn i hi)
      · rw [e3]
        exact apart_of_ne (by decide) (by decide) fun i hi j hj e ↦
          (aS.2 j hj).1 (e ▸ frameIn i hi)
      · rw [e18]; exact gotF malloc_mem
      · rw [e19]; exact gotF calloc_mem
      · rw [e20]; exact gotF free_mem
      · exact absurd rfl hne
    · rcases ho with ho | ho
      · exact (hx.frameByte hi).2.2 ho
      · exact (hx.stackOff (frameIn i hi)).1 ho
  · refine ⟨⟨e17, e5, e3, e18, e19, e20, e21⟩, ?_, hm.df.trans hx.df⟩
    refine hx.rtNow0.keep hk hW fun a ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hx.stackOff ?_
    simp only [List.mem_singleton] at hq
    subst hq
    have hb' : b = x.rsp0 - 48#64 := by
      have : (some (g0 x 17, 56) : Option (BitVec 64 × Nat)) = some (b, sz) := hb
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      rw [← this.1, g0_17]
    subst hb'
    exact hx.pushIn (lo := 0) (hi := 48) (by decide) h1 h2

end

end

end ProverAsm.Witness.X64.BlockLanes.Into
