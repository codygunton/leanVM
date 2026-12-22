module

public import ProverAsm.Bus.X64.LayoutTables.DropForm.Back

/-!
# `drop_glue::<Form>`: the key's buffer

At the key of entry `k` (`ks`): a capacity of `0` goes back to the loop's head; otherwise `free`
takes the key's buffer, after which (`fr`) the loop's head follows (`ks_step`, `fr_step`). The
iterator is after `k + 1` entries, the key's block freed when it has one.
-/

@[expose] public section

namespace ProverAsm.Bus.X64.LayoutTables.DropForm

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.DyingNext (InBlocks RtI Keep Mem Front IterAt Hn count restBlocks
  inRange_off inRange_nat nodup_of_apart apart_of_mem)
open ProverX64V3Clmul.Verifier.LayoutFormForm

set_option Elab.async false

section
variable [Host] {k : Nat} {rt : Runtime} {S Sf : Nat} {σ0 : RtState} {t : Option Node} {h : Nat}
  {m0 : MachineData}

theorem fact3 {g : Nat → BitVec 64} {d : MachineData} :
    fact rt σ0 t h m0 3 g d = ∃ k F, Pend rt σ0 t h m0 (k + 1) F d := rfl
omit [Host] in
theorem μ3 {g : Nat → BitVec 64} {d : MachineData} : μ m0 3 g d = 4 * len m0 d + 4 := rfl

omit [Host] in
/-- The iterator after `k + 1` entries of a tree. -/
theorem frAt_succ (n : Node) (kk : Nat) : frAt (some n) h (kk + 1) = .edge n h (kk + 1) := rfl

/-- **At the key**: back to the loop's head, directly or after `free` of its buffer. -/
theorem ks_step (hp : Placed code k) (C : Ctx rt S σ0 (formBlocks t) m0) (hfree : FreeSpec rt Sf)
    (hSf : Sf + 128 ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn ks (fact rt σ0 t h m0 2) g st) :
    Eventually (step1 Host.exe) (fun st' => (∃ g', At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn top
      (fact rt σ0 t h m0 0) g' st' ∧ μ m0 0 g' st'.data < μ m0 2 g st.data) ∨
      ∃ g', At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn fr (fact rt σ0 t h m0 3) g' st' ∧
        μ m0 3 g' st'.data < μ m0 2 g st.data) st := by
  obtain ⟨kk, F, n, x, rfl, hlt, hx, hM, hF, hperm, hit, hcap, hptr, hcap63, y, hy, hyin⟩ :=
    (fact2 ▸ hA.p : ∃ k F, AtKey rt σ0 t h m0 k F (g 23) st.data)
  have hT := C.T; have htop := C.top; have h128 := C.S128
  have hbase := C.base_toNat
  have hitn := C.it_toNat
  have r0 : (ks.envAt k g st.data).regions[0]? = some (base m0, 136) := frame0 hA (by decide)
  have r1 : (ks.envAt k g st.data).regions[1]? = some (gotAddr "free", 8) := (std_regions hA (by decide)).2
  have r2 : (ks.envAt k g st.data).regions[2]? = some (g 23, 24) := rfl
  have hb2 : (ks.envAt k g st.data).base 2 = g 23 := Env.base_eq r2
  have hnd := nodup_of_apart C.pw (formBlocks_pos (some n))
  have hlen : len m0 st.data = count n - (kk + 1) := len_of_usize hit.2.2.2.2.2.1
  have hcapL : (ks.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 x.1.cap :=
    LayoutOf.DyingNext.load_usize (by
      rw [hb2, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcap)
  have hptrL : (ks.envAt k g st.data).load 2 8 8 = x.1.ptr :=
    (LayoutOf.DyingNext.load_usize (by rw [hb2]; exact hptr)).trans (by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  -- the live nodes and the keys left
  obtain ⟨hR, -⟩ := part_facts hperm hnd
  obtain ⟨hybs, hyF, -⟩ := hR y hy
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wKs ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hcs, hpc⟩ => ?_, fun st1 ⟨hm, hcs, hpc⟩ => ?_, trivial⟩
  · -- no buffer: back to the loop's head
    have h0 : (SBool.cmp .eq .W64 (.load 2 0 8) (.lit 0)).eval (ks.envAt k g st.data) = true := hcs.1
    have hc0 : x.1.cap = 0 := by
      simp only [SBool.eval, Sym.eval, LayoutOf.DyingNext.cmp_eq, hcapL, beq_iff_eq] at h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcap.1, Nat.zero_mod] at this
      exact this
    have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by decide +kernel)
    have hkb : keysFrom n kk = keysFrom n (kk + 1) := by
      rw [keysFrom_succ hx]; simp [Buf.block, hc0]
    have hM' := mem_leaf C hA (by decide) hm (lim := []) (by decide +kernel) (by decide) hF hM
    have hP : Pend rt σ0 (some n) h m0 (kk + 1) F st'.data := by
      refine ⟨hlt, hM', hF, ?_, ?_⟩
      · rw [frAt_succ]; simpa only [Front.blocks, keysOf, ← hkb] using hperm
      · rw [frAt_succ, hd]; exact hit
    refine .done _ (.inl ⟨_, hA.next (B := top) hm hpc e_ks_top (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
      (by rw [fact0]; exact ⟨kk + 1, F, hP⟩), ?_⟩)
    rw [μ0, μ2]
    have : len m0 st'.data = len m0 st.data := by unfold len; rw [hd]
    omega
  · -- `free` of the key's buffer
    have h0 : (SBool.cmp .eq .W64 (.load 2 0 8) (.lit 0)).eval (ks.envAt k g st.data) = false := hcs.1
    have hc0 : x.1.cap ≠ 0 := fun hc => by
      simp [SBool.eval, Sym.eval, LayoutOf.DyingNext.cmp_eq, hcapL, hc] at h0
    let xb : BitVec 64 × Nat := (x.1.ptr, 8 * x.1.cap)
    have hkb : keysFrom n kk = xb :: keysFrom n (kk + 1) := by
      rw [keysFrom_succ hx]; simp [Buf.block, hc0, xb]
    have hperm' : (F ++ [xb] ++ (restBlocks n (kk + 1) ++ keysFrom n (kk + 1))).Perm
        (formBlocks (some n)) := by
      refine List.Perm.trans ?_ hperm
      rw [hkb]
      simp only [List.append_assoc, List.singleton_append]
      exact List.Perm.append_left F List.perm_middle.symm
    obtain ⟨hX, -⟩ := part_facts hperm' hnd
    obtain ⟨hxb, hxF, hxR⟩ := hX xb List.mem_cons_self
    have hyx : y ≠ xb := fun he => hxR (List.mem_append_left _ (he ▸ hy))
    have hk1 : Kept m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hww : writesWithin wKs.S1 [(0, 0, 8)] = true := by decide +kernel
    have hrsp : rspOf st1.data = base m0 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ (show wKs.S1.reg .rsp = some (.ptr 0 0) by decide +kernel)]
      show (ks.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq r0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hrdi : reg st1.data .rdi = xb.1 := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi _ (show wKs.S1.reg .rdi = some (.load 2 8 8) by decide +kernel)]
      exact hptrL
    have hM1 := mem_leaf C hA (by decide) hm hww (by decide) hF hM
    obtain ⟨hdf1, ⟨σ, hrt⟩, hkeep⟩ := hM1
    have hPc := free_pre C hSf hrsp hk1 hF hrt hkeep hxb hxF hrdi hdf1
    -- the leaf writes the return address only, below the iterator
    have hso := hm.sameOutside_within hA.wf hww
    have hio : ∀ i < 72, st1.data.dmem.get? (itA m0 + BitVec.ofNat 64 i) =
        st.data.dmem.get? (itA m0 + BitVec.ofNat 64 i) := fun i hi => by
      have hn : ¬∃ p ∈ [(0, 0, 8)], ∃ b sz, (ks.envAt k g st.data).regions[p.1]? = some (b, sz) ∧
          b.toNat + p.2.1 ≤ (itA m0 + BitVec.ofNat 64 i).toNat ∧
          (itA m0 + BitVec.ofNat 64 i).toNat < b.toNat + p.2.2 := fun ⟨q, hq, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_singleton] at hq
        subst hq
        rw [r0] at hb
        cases hb
        dsimp only at h1 h2
        rw [toNat_add_ofNat _ _ (by omega), hitn] at h1 h2
        omega
      exact hso _ hn
    -- a byte of the cut's regions is none of `free`'s
    have hreg : ∀ (r : Nat) (b : BitVec 64) (nb : Nat), (ks.envAt k g st.data).regions[r]? = some (b, nb) →
        ∀ i < nb, ¬(σ.own (b + BitVec.ofNat 64 i) ∨ scratch st1.data Sf (b + BitVec.ofNat 64 i) ∨
          InRange xb.1 xb.2 (b + BitVec.ofNat 64 i)) := fun r b nb hr i hi hc => by
      have hr3 : r < 3 := by
        have := (Cut.regions_get ks.toCut g r).symm.trans hr
        rcases Nat.lt_or_ge r 3 with h' | h'
        · exact h'
        · rw [List.getElem?_eq_none (by simp [ks, mk, rs0]; omega)] at this; cases this
      match r, hr3 with
      | 0, _ =>
        rw [r0, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hx' : (base m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 128 + i := by
          rw [toNat_add_ofNat _ _ (by omega), hbase]
        obtain ⟨-, -, hnb, -, -⟩ := frame_facts C (a := base m0 + BitVec.ofNat 64 i) (by omega) (by omega)
        rcases hc with hc | hc | hc
        · exact frame_not_own C hF hrt (by omega) (by omega) hc
        · have := (callee_out C hSf hrsp hc).2.1; omega
        · exact hnb ⟨xb, hxb, hc⟩
      | 1, _ =>
        rw [r1, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hgs := C.pre.2.2.2.2.1.1 "free" (by simp [runtimeSyms])
        rcases hc with hc | hc | hc
        · rcases hrt.2.1 _ hc with h' | h' | ⟨f, hf, hin⟩
          · exact hgs.2.2 i hi h'
          · have := hgs.1.1 i hi
            unfold Unm at h'; rw [Option.isNone_iff_eq_none.mp h'] at this; cases this
          · exact (C.blk f (hF f hf)).2.2.2.2.2.2.1 "free" (by simp [runtimeSyms]) i hi hin
        · exact C.pre.2.2.2.2.2 "free" (by simp [runtimeSyms]) i hi (callee_out C hSf hrsp hc).2.2
        · exact (C.blk xb hxb).2.2.2.2.2.2.1 "free" (by simp [runtimeSyms]) i hi hc
      | 2, _ =>
        rw [r2, Option.some.injEq, Prod.mk.injEq] at hr
        obtain ⟨rfl, rfl⟩ := hr
        have hin := hyin i hi
        obtain ⟨-, hmapy, hnwy, -, -, -, -, hapy⟩ := C.blk y hybs
        have hyn := inRange_nat hnwy hin
        obtain ⟨j, hj, hje⟩ := addr_of_range hyn.1 hyn.2
        rcases hc with hc | hc | hc
        · rw [hje] at hc
          exact (blk_not_own C hF hrt hybs hyF hj).1 hc
        · have hs := (callee_out C hSf hrsp hc).2.2
          unfold scratchRet at hs
          rw [inRange_iff (by rw [C.stk]; omega), C.stk] at hs
          unfold Apart at hapy
          rw [C.stk] at hapy
          omega
        · have hap := apart_of_mem C.pw hybs hxb hyx
          obtain ⟨-, -, hnwx, -⟩ := C.blk xb hxb
          have := inRange_nat hnwx hc
          unfold Apart at hap; omega
  refine Eventually.mono (At2.call hA hm hpc (hfree σ xb.2) hPc rfl (σ := []) (res := [])
    (resM := []) (p := 2) (lim := [(0, 0, 8)]) (clim := []) (cp := [])
    (P' := fun g' d => fact rt σ0 (some n) h m0 3 g' d ∧ μ m0 3 g' d < μ m0 2 g st.data) e_ks_fr ?_)
    fun st2 h2 => .inr ⟨_, { h2 with p := h2.p.1 }, h2.p.2⟩
  intro st2 ⟨hpost, hdf2⟩
  obtain ⟨hM2, σ', hrp⟩ := mem_free C hSf hrsp hk1 hF hrt hkeep hxb hrdi hpost hdf2
  -- the iterator's bytes are kept
  have hio2 : ∀ i < 72, st2.data.dmem.get? (itA m0 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (itA m0 + BitVec.ofNat 64 i) := fun i hi => by
    have hx' : (itA m0 + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 120 + i := by
      rw [toNat_add_ofNat _ _ (by omega), hitn]
    obtain ⟨hm0, -, hnb, -, -⟩ := frame_facts C (a := itA m0 + BitVec.ofNat 64 i) (by omega) (by omega)
    rw [← hio i hi]
    refine (hrp.2.2.2.1 _ fun hc => ?_).symm
    rcases hc with hc | hc | hc | hc
    · exact frame_not_own C hF hrt (by omega) (by omega) hc
    · have := (callee_out C hSf hrsp hc).2.1; omega
    · exact hnb ⟨xb, hxb, hc⟩
    · have := hk1 _ hm0; rw [Option.isNone_iff_eq_none.mp hc] at this; cases this
  have hit2 : IterAt st2.data.dmem (itA m0) (.edge n h (kk + 1)) :=
    LayoutOf.DyingNext.iterAt_congr hit hio2 fun b hb i hi => by
      obtain ⟨hbs, hbF, -⟩ := hR b hb
      have hbx : b ≠ xb := fun he => hxR (List.mem_append_left _ (he ▸ hb))
      rw [hM2.2.2 b hbs (by simpa [hbF] using hbx) i hi, hM.2.2 b hbs hbF i hi]
  refine ⟨CallEff.of_rtpost hrp hk1 (fun a ha => ?_) (fun a ha => .inl (callee_out C hSf hrsp ha).1)
      (fun a ha => .inl (.inr (.inr ⟨xb, hxb, ha⟩)))
      (fun r b nb hr j hj => hm.kept_ro hA.wf _ (hA.wf.mapped r b nb hr j hj)) hreg,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a ha => ha.elim (fun ha => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) ha)) (fun ha => ha.elim), ?_, ?_⟩
  · rcases hrt.2.1 a ha with h' | h' | ⟨f, hf, hin⟩
    · exact .inl (.inl h')
    · exact .inr h'
    · exact .inl (.inr (.inr ⟨f, hF f hf, hin⟩))
  · rw [fact3]
    refine ⟨kk, F ++ [xb], hlt, hM2, fun f hf => ?_, ?_, by rw [frAt_succ]; exact hit2⟩
    · rcases List.mem_append.mp hf with hf | hf
      · exact hF f hf
      · rw [List.mem_singleton.mp hf]; exact hxb
    · rw [frAt_succ]; simpa only [Front.blocks, keysOf, List.append_assoc] using hperm'
  · rw [μ3, μ2, hlen, len_of_usize hit2.2.2.2.2.2.1]
    omega

/-- **After `free`**: back to the loop's head. -/
theorem fr_step (hp : Placed code k) (C : Ctx rt S σ0 (formBlocks t) m0) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn fr (fact rt σ0 t h m0 3) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 128 (Out σ0 S m0 (formBlocks t)) Hn top
      (fact rt σ0 t h m0 0) g' st' ∧ μ m0 0 g' st'.data < μ m0 3 g st.data) st := by
  obtain ⟨kk, F, hk1, hM, hF, hperm, hit⟩ := (fact3 ▸ hA.p : ∃ k F, Pend rt σ0 t h m0 (k + 1) F st.data)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wFr ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq_ro hA.wf (by decide +kernel)
  have hM' := mem_leaf C hA (by decide) hm (lim := []) (by decide +kernel) (by decide) hF hM
  refine .done _ ⟨_, hA.next (B := top) hm hpc e_fr_top (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    (by rw [fact0]; exact ⟨kk + 1, F, hk1, hM', hF, hperm, by rw [hd]; exact hit⟩), ?_⟩
  rw [μ0, μ3]
  have : len m0 st'.data = len m0 st.data := by unfold len; rw [hd]
  omega

end

end ProverAsm.Bus.X64.LayoutTables.DropForm

end
