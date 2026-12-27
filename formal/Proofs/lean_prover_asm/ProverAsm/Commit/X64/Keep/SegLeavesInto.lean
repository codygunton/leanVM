module

public import ProverAsm.Commit.X64.Absorb.CU
public import ProverAsm.Commit.X64.Keep.SegLeaves
import all ProverAsm.Commit.X64.Absorb.CU

/-!
# An uncut tree's block from its claim to `complete`'s first `lock xadd`, the accesses confined

In an uncut tree `absorb` hashes the block's rows into the block's leaves and calls `complete`. This file confines the
part that `Keep/SegLeaves.lean` leaves open, for this tree only, so the whole run is confined.

The step lemmas done again here, since `Absorb` has them in `step1` only:

- `Absorb.cU_of_ret`: the last part of `Absorb.cU_leaf`. The state at the return of `LeafHasher::hash` is at the cut
  `cU`. No step is run.
- `Absorb.cU_intoR`: `Absorb.cU_into`, under any step relation that takes `absorb`'s own steps (`LiftL`), with the
  builder's addresses in its end (`IntoAt`).

The runs, with the sets of `Keep/SegLeaves.lean`:

- `Absorb.cS_to_intoIn`: from `cS` to a stop or to `complete`'s entry, within `blockRd` and `blockWr`: the only bytes
  written are the stack's and those of the block's leaf digests.
- `cS_to_xaddIn_uncut`: from `cS` to a stop, to `absorb`'s epilogue after `complete` returned, or to the `lock xadd`,
  within `segRd` and `segWr`: from `complete`'s entry on, the bytes written can be anywhere in the nodes' buffer.

Not here: a cut tree (`st.cut ≠ 0`), whose run from the division on is not confined, the `lock xadd` itself, and the
model's state.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement.Keccak (LeafHashPost leafHashStack leafHashSym)
open ProverAsm.Contract.Commit (length_flatMap_toBytes)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- The walk re-run with the builder and `memcpy`'s slot read-only has the same leaves: it stores to neither. -/
theorem wURo : runRo code (jumpTable code) cuts cU.i cU.S [1, 2] = run code (jumpTable code) cuts cU.i cU.S := by
  rw [wU]; decide +kernel

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **At `cU` from the return of `LeafHasher::hash`** (the last part of `cU_leaf`): the hash was called at `s1`, a
leaf of the walk from `cS`, and its contract's postcondition holds at `s2`, at the call's return address. -/
theorem cU_of_ret (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) (hS : fsz ≤ S) {Sl : Nat}
    (hSl : leafHashStack Sl + fsz ≤ S) {g : Nat → BitVec 64} {s0 s1 s2 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own))
    (hm : Match (cS.envAt k g s0.data) wS.S0 s1.data) (hcut : st.cut = 0)
    (hret : retOf s1.data = Host.addrOf (k + cU.i)) (h2 : RetOf (LeafHashPost Sl) s1.data s2) :
    ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
      (PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s2
        (rtRel σ0.own) := by
  have hrt := apre_rt h
  obtain ⟨hd, h24f, -, hsh, hbl, hon, hkx⟩ := hA.p
  obtain ⟨-, -, h20, -⟩ := id hsh
  obtain ⟨hpow, -, -, hfn, -⟩ := id hbl
  obtain ⟨-, ⟨K, hK, -⟩, -, hleaf, -⟩ := apre_b h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hDB : DirtyB fsz 328 288 312 cS = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  have hn0 : 0 < (g 20).toNat := by rw [hpow]; exact Nat.two_pow_pos _
  obtain ⟨⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩, -, hleafS⟩ := leaf_call h hS hSl hA hm hcut
  rw [rows_length hsh] at hr8
  obtain ⟨hout, hnwO, hO, hapO, -, hapC⟩ := out_facts h hn0 (leaves_fit h hcut hfn)
  generalize hout' : np + BitVec.ofNat 64 (32 * first) = out at hrcx hout hnwO hO hapO hapC
  -- memory after the walk to the call
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptOff σ0.own m0.dmem s1.data.dmem := hA.kept.off.trans_kept hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno ↦
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb ↦ hno (once_of_lt hnwP hb))
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a ↦ xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cS.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr ↦ by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  obtain ⟨σ, -, hσ, -⟩ := id hon
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eU_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho ↦ (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  refine ⟨_, At2.call_result hA hm (B := cU) rfl (σ := []) (res := []) (resM := []) (p := 3)
    (lim := limF) (clim := []) (cp := []) (H' := fun _ _ ↦ False)
    (P' := PU rt S lanes σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs)
    (Rc := fun a ↦ scratch s1.data (leafHashStack Sl) a ∨ InRange out (32 * (g 20).toNat) a) eU_ok
    (h2.1.trans hret) h2.2.1 h2.2.2 ?_⟩
  intro st2 hpost
  obtain ⟨hdig, ⟨hfr, hsv⟩, hdf2⟩ := hpost
  rw [hrdi, hrsi, hrcx, hr8, hrdx] at hdig
  rw [hrcx, hr8] at hfr
  refine ⟨⟨hfr.mono fun a ha ↦ .inr (.inl (ha.elim .inr .inl)), fun a ha ↦ ha.elim
      (fun hs ↦ .inl (callee_out hrt hSl hrsp hs).1) (fun ho ↦ .inl (.inr (.inr (hO a ho).1))),
      fun r b n hr i hi hrc ↦ (hregOk r b n hr).call_apart hrt hSl hX hσ1 hrsp
        (G := InRange out (32 * (g 20).toNat)) (fun a h ↦ (hO a h).1) hi
        (hrc.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inr h))), Kept.toRel hsv.2, hsv.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eU_cov h))
      (fun h ↦ .inr (.inl h)), ?_⟩
  -- at `cU`
  rw [show gC [] [] [] (cS.envAt k g s0.data) st2.data = g from funext fun _ ↦ rfl]
  have hst2 : ∀ a, ¬scratchRet m0 S a → ¬InRange out (32 * (g 20).toNat) a →
      st2.data.dmem.get? a = s1.data.dmem.get? a := fun a hs ho ↦
    hfr a fun h' ↦ h'.elim ho fun h' ↦ hs (callee_stack hrt hSl hrsp (scratchRet_of_scratch h')).1
  have hnwB : NoWrap (reg m0 .rdi) builderBytes := hnwP
  have hnotB : ∀ i < 328, ¬InRange out (32 * (g 20).toNat) (reg m0 .rdi + BitVec.ofNat 64 i) :=
    fun i hi ↦ not_inRange_of_apart hnwB hnwO (apart_symm hapO) hi
  refine ⟨hcut, hd, h24f, hdf2, hsh, hbl, ?_, fun a ha hm0 hno ↦ ?_, fun fp' hol' ↦ ?_⟩
  · -- the flags
    refine (hon.of_same hrt hleafS hk1 (once_off h) rfl).of_sameR hrt (R := InRange out (32 * (g 20).toNat))
      (hfr.mono fun a ha ↦ ha.elim .inr fun h' ↦ .inl (callee_stack hrt hSl hrsp (scratchRet_of_scratch h')).1)
      hsv.2 (fun i hi ↦ ⟨once_off h i hi, by
        simp only [off]; rw [addr_add]; exact hnotB _ (by omega)⟩)
      (fun a ha ↦ ⟨(hO a ha).2.2.1, (hO a ha).2.2.2.1⟩)
      (fun l hl i hi hr ↦ xn_not_got h hl hi (hO _ hr).2.1)
      (fun σ' fl hn hs i hi hr ↦ xn_not_flag h hn hs (hO _ hr).2.1 (hO _ hr).2.2.2.1 hi rfl) rfl
  · -- the nodes and the counters but the leaves' slots
    rw [hout'] at hno
    exact (hst2 a (xa_off h (xn_xa ha)) hno).trans ((hleafS a (xa_off h (xn_xa ha))).trans (hkx a ha hm0))
  · -- the builder of `leavesSt`
    refine builderAt_transport (apre_b h) (by simp [leavesSt]) (by simp [leavesSt]) (by simp [leavesSt])
      (by simp [leavesSt]) (by simp [leavesSt]) (fun i hi hi' ↦ ?_) (fun a ha hm0 ↦ ?_)
        (fun h1 i hi ↦ hsv.2 _ (hk0 _ ?_ (h1 i hi))) ?_ hol'
    · refine (hst2 _ (p_mine h hi).2.2.1 (hnotB i hi)).trans (hmine _ (p_mine h hi) ?_)
      unfold off
      rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
        toNat_add_ofNat _ _ (by omega)]
      omega
    · have hxn : Xn m0 st np up ups a := by
        obtain ⟨r, hr, hin⟩ := ha
        exact ⟨r, List.mem_of_mem_tail hr, hin⟩
      obtain ⟨r, hr, hin⟩ := ha
      refine (hst2 a (xa_off h (xn_xa hxn)) fun ho ↦ ?_).trans ((hleafS a (xa_off h (xn_xa hxn))).trans
        (hkx a hxn hm0))
      have hr' : r ∈ aRs m0 st np up ups fp xs :=
        mem_aRs_of_tail (mem_tail_of_none (List.mem_of_mem_tail hr))
      have hnr := (aRs_off h hr').1.1
      obtain ⟨i, hi, rfl⟩ := addr_of_range ((inRange_iff hnr).mp hin).1 ((inRange_iff hnr).mp hin).2
      exact not_inRange_of_apart hnr hnwO (apart_symm (hapC r hr)) hi ho
    · exact xn_not_own h ⟨(np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)), by simp [builderRegions],
        ProverAsm.Runtime.inRange_add hi⟩
    · -- the nodes: the block's leaves from the hasher's digests, the others as at the entry
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hmapN, hnodes, -⟩ := apre_b h
      rw [hcut, Nat.shiftRight_zero] at hmapN
      have hNmem0 : (np, 32 * ((2 * st.numLeaves) >>> st.cut - 1)) ∈
          (builderRegions (reg m0 .rdi) np up ups none st).tail := by simp [builderRegions]
      rw [hcut, Nat.shiftRight_zero] at hNmem0
      have hlen : (rowsOf st.leaves.rowBytes xs).length = (g 20).toNat := by
        simp only [rowsOf, List.length_map, List.length_range, length_flatMap_toBytes, h20]
      intro j i v hcj hjl hiw hv
      simp only [leavesSt, Builder.width, Builder.hashLeaves_numLeaves, Builder.hashLeaves_cut, hcut] at hcj hjl hiw ⊢
      rw [leavesSt, hashLeaves_nodes] at hv
      have hiN : i < st.numLeaves >>> j := hiw
      have hjK : j ≤ K := by rw [hK, Nat.log2_two_pow] at hjl; exact hjl
      have hsl := slot_lt (k := K) (c := 0) (Nat.zero_le j) hjK (by rw [← hK]; exact hiN)
      rw [← hK] at hsl
      split at hv
      · rename_i hb
        obtain ⟨rfl, hfi, hil⟩ := hb
        rw [hlen] at hil
        obtain rfl := Option.some.inj hv
        -- the hasher and the rows the call read
        have hnotO : ∀ i < 328, (i < 288 ∨ 312 ≤ i) →
            ¬InRange (off (reg m0 .rdi) 288) 24 (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi hi' ↦ by
          unfold off
          rw [inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega),
            toNat_add_ofNat _ _ (by omega)]
          omega
        obtain ⟨hst, hstate⟩ := leafHasherAt_stmt (leafHasherAt_tr (d' := s1.data.dmem)
          (fun i hi hi' ↦ hmine _ (p_mine h hi) (hnotO i hi hi')) hleaf)
        have hrows := rows_bytesOf h hmine
        have hd1 := hdig _ _ _ hst
        rw [hstate, lanesOf_stateBytes, hrows] at hd1
        have hd2 := bytesAt_flatMap_range (w := 32) (fun _ ↦ length_digestBytes _) hd1 (i := i - first) (by omega)
        rw [leafDigest_row _ _ (by rw [hlen]; omega)] at hd2
        rw [Nat.sub_self, Nat.zero_add]
        rw [show off np (32 * i) = out + BitVec.ofNat 64 (32 * (i - first)) by
          rw [← hout']; unfold off; rw [addr_add]; congr 2; omega]
        exact hd2
      · rename_i hb
        have hB := hnodes j i v (by rw [hcut]; exact hcj) hjl hiw hv
        rw [hcut] at hB
        intro t ht
        rw [length_digestBytes] at ht
        rw [← hB t (by rw [length_digestBytes]; exact ht)]
        generalize hs : flatStart st.numLeaves j - flatStart st.numLeaves 0 + i = sl at hsl hB
        have ha : off np (32 * sl) + BitVec.ofNat 64 t = np + BitVec.ofNat 64 (32 * sl + t) := by
          unfold off; rw [addr_add]
        have hL : 32 * sl + t < 32 * (2 * st.numLeaves - 1) := by omega
        have hxn : Xn m0 st np up ups (off np (32 * sl) + BitVec.ofNat 64 t) := by
          rw [ha]; exact ⟨_, hNmem0, ProverAsm.Runtime.inRange_add hL⟩
        have hm0 : (m0.dmem.get? (off np (32 * sl) + BitVec.ofNat 64 t)).isSome := by
          rw [ha]; exact hmapN _ hL
        refine (hst2 _ (xa_off h (xn_xa hxn)) fun ho ↦ ?_).trans
          ((hleafS _ (xa_off h (xn_xa hxn))).trans (hkx _ hxn hm0))
        -- the slot is not one of the block's leaves
        have hout_sl : sl < first ∨ first + (g 20).toNat ≤ sl := by
          by_cases hj0 : j = 0
          · subst hj0
            simp only [Nat.sub_self, Nat.zero_add] at hs
            subst hs
            rw [hlen] at hb
            omega
          · have : st.numLeaves ≤ flatStart st.numLeaves j := by
              unfold flatStart
              have : (2 * st.numLeaves) >>> j ≤ st.numLeaves := by
                rw [Nat.shiftRight_eq_div_pow]
                calc 2 * st.numLeaves / 2 ^ j ≤ 2 * st.numLeaves / 2 ^ 1 :=
                      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) (by omega)) (by decide)
                  _ = st.numLeaves := by omega
              omega
            simp only [flatStart, Nat.shiftRight_zero, Nat.sub_self, Nat.sub_zero] at hs this ⊢
            omega
        rw [ha] at ho
        have hnwN := (apre_b h).2.2.2.2.2.2.2.2.2.2.1
        unfold NoWrap at hnwN
        rw [hcut, Nat.shiftRight_zero] at hnwN
        rw [inRange_iff hnwO, toNat_add_ofNat _ _ (by omega), hout] at ho
        omega

/-- **From `cU` to `complete`'s entry** (`cU_into`), writing the stack alone, under any step relation that takes
`absorb`'s own steps (`LiftL`). The end names the builder's addresses (`Keep.IntoAt`). -/
theorem cU_intoR {tr : MachineState → (MachineState → Prop) → Prop} (hlift : LiftL S m0 tr)
    (hp : NativeRustcX64.Placed code k) (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0)
    (hC : HashedOk st first xs) (hS : fsz ≤ S) {Sc : Nat} (hSc : Sc + fsz ≤ S)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cU
      (PU rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g s0
        (rtRel σ0.own)) :
    Eventually tr (Keep.IntoAt Sc m0 st np up ups fun s ↦ ∃ g', AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
      (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)) s0 := by
  have hrt := apre_rt h
  obtain ⟨hS0, hS1⟩ := stack_facts hrt
  obtain ⟨hcut, hd, h24f, hdf, hsh, hbl, hon, hkx, hB⟩ := hA.p
  obtain ⟨hpow, -, hal, hfn, h24⟩ := id hbl
  obtain ⟨hlanes, ⟨K, hK, hK62⟩, -⟩ := apre_b h
  have hf4 : (g 4).toNat = first := by rw [show g 4 = reg m0 .rsi from hA.fixed.regs .rsi]; exact apre_first h
  have hreg := rs3_regions (k := k) hA rfl rfl (d := s0.data)
  have hb0' : (cU.envAt k g s0.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 fsz, fsz + 8) := by
    rw [hreg]; rfl
  have hb1 : (cU.envAt k g s0.data).regions[1]? = some (reg m0 .rdi, 328) := by rw [hreg]; rfl
  have hDB : DirtyB fsz 328 288 312 cU = true := by decide
  have hnwP : (reg m0 .rdi).toNat + 328 ≤ 2 ^ 64 :=
    (aRs_off h (r := (reg m0 .rdi, builderBytes)) (by simp [aRs, builderRegions])).1.1
  -- the model: the block `first >> c` of `n = 2^c` leaves
  generalize hc : (g 25).toNat = c at hpow hd hon h24
  generalize hn : (g 20).toNat = n at hpow hal hfn hkx
  have hlen : (rowsOf st.leaves.rowBytes xs).length = n := (rows_length hsh).trans hn
  obtain ⟨hcK, hfirst, hgK⟩ := block_facts hbl hK hc
  obtain ⟨hgrow, hok⟩ := hC
  simp only [hashedSt, hcut, ↓reduceIte, Nat.shiftRight_zero, hlen] at hgrow hok
  have hst : absorbSt st first xs = Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n := by
    show st.absorb keccakF1600 first _ = _
    rw [Builder.absorb_eq (π := keccakF1600), ite_eq_left hcut, hlen]
  -- the flags and the builder at `cU`
  obtain ⟨σ, fl, hσ, -, hol0, -, -, hnone, hsome⟩ := id hon
  have hpos : 0 < fl.2 := flags_pos h hbl h24f (fun h0 ↦ (hnone h0).1) hsome
  have hB0 := hB fl hol0
  -- the walk stores to the frame alone
  have hsub : ∀ r ∈ cU.ro, r ∈ [1, 2] := by decide
  refine At2.walkRo hlift hp hA hsub (lead_in (A := cU) hrt hS hreg) (cuts := cuts) (jt := jumpTable code)
    (wURo.trans wU) ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hleafS : SameOutside s0.data.dmem s1.data.dmem (scratchRet m0 S) := same_leaf hrt hS hA rfl hm eC_ww
  have hk1 : Kept s0.data.dmem s1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptOff σ0.own m0.dmem s1.data.dmem := hA.kept.off.trans_kept hk1
  have hmine : ∀ a, MineF σ0 S m0 (Xa m0 st np up ups fp) a → ¬InRange (off (reg m0 .rdi) 288) 24 a →
      s1.data.dmem.get? a = m0.dmem.get? a := fun a ha hno ↦
    (hleafS a ha.2.2.1).trans (mineB_kept hrt hS hA hDB ha fun hb ↦ hno (once_of_lt hnwP hb))
  have hnN : (leavesSt st first xs).numLeaves = st.numLeaves := by simp
  have hnc : (leavesSt st first xs).cut = st.cut := by simp
  have hcN : (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n).numLeaves = st.numLeaves := by simp
  have hcc : (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n).cut = st.cut := by simp
  -- the builder at the call
  have hol1 : OnceLockAt s1.data.dmem (off (reg m0 .rdi) 288) (some fl) :=
    onceLockAt_of_agree hol0 (fun i hi ↦ hleafS _ (once_off h i hi)) hk1
  have hB1 : BuilderAt s1.data.dmem (reg m0 .rdi) 4 (leavesSt st first xs) np up ups (some fl) :=
    builderAt_of_same h hnN hnc hB0 hol0 hleafS hk1
  -- the call's arguments
  have hrsp : rspOf s1.data = rspOf m0 - BitVec.ofNat 64 fsz := by
    rw [show rspOf s1.data = _ from hm.regs .rsp _ wU_call_regs.2.2.2.2]
    exact (eval_ptr hb0' 0).trans (BitVec.add_zero _)
  have hrdi : reg s1.data .rdi = reg m0 .rdi := by
    rw [show reg s1.data .rdi = _ from hm.regs .rdi _ wU_call_regs.1]
    exact (eval_ptr hb1 0).trans (BitVec.add_zero _)
  have hrsi : (reg s1.data .rsi).toNat = 0 := by
    rw [show reg s1.data .rsi = _ from hm.regs .rsi _ wU_call_regs.2.1]; rfl
  have hrdx : (reg s1.data .rdx).toNat = first := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ wU_call_regs.2.2.1]; exact hf4
  have hrcx : (reg s1.data .rcx).toNat = n := by
    rw [show reg s1.data .rcx = _ from hm.regs .rcx _ wU_call_regs.2.2.2.1]; exact hn
  have hPc : CompletePre Sc 4 (leavesSt st first xs) np up ups (some fl) 0 first n s1.data :=
    completePre h hSc ((df_leaf hm).trans hdf) hk0 hrsp hmine hnN hnc hB1 (fun h0 ↦ (hnone h0).2) hsome hpos
      hrdi hrsi hrdx hrcx (by simp [hcut]) ⟨c, hpow⟩ hal (by simpa [Builder.width] using hfn) hok
  -- the runtime at the call
  have hX : ∀ a, Xa m0 st np up ups fp a → ¬scratchRet m0 S a := fun a ↦ xa_off h
  have hregOk : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (cU.envAt k g s0.data).regions[r]? = some (b, n) →
      RegOk σ0 S m0 (Xa m0 st np up ups fp) fsz b n := fun r b n hr ↦ by
    rw [hreg] at hr
    exact aregs_ok h (List.mem_of_getElem? hr)
  have hσ1 : RtIn rt σ0 m0 (Xa m0 st np up ups fp) σ s1.data :=
    rtIn_leaf hrt hS hX hA hregOk hm eC_ww (by decide) (got_not_frame hrt hS hA rfl (by decide))
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun a ho ↦ (hσ.2.2.2 a ho).imp_right (Or.imp_right False.elim)⟩
  have hW : ∀ a, BuilderWrites (reg m0 .rdi) np up ups
      (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n) a → Xn m0 st np up ups a :=
    fun a hw ↦ builderWrites_xn h hcN hcc hw
  refine .done _ ⟨hpc.1, hrsp, hrdi, _, _, _, _, _, hnN, hnc, hPc, fun s2 hpc2 hsp2 hq ↦ ⟨_, At2.call_result hA hm
    (B := cC) rfl (σ := []) (res := []) (resM := []) (p := 3) (lim := limF) (clim := []) (cp := [])
    (H' := fun _ _ ↦ False)
    (P' := PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs)
    (Rc := fun a ↦ scratch s1.data Sc a ∨ BuilderWrites (reg m0 .rdi) np up ups
      (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n) a) eC_ok (hpc2.trans hpc.2) hsp2 hq
    ?_⟩⟩
  rintro st2 ⟨hB2, hdf2, hfr, hsv⟩
  rw [hrdi] at hB2 hfr
  refine ⟨⟨hfr.mono fun a ha ↦ .inr (.inl ha), fun a ha ↦ ha.elim
      (fun hs ↦ .inl (callee_out hrt hSc hrsp hs).1) (fun hw ↦ .inl (.inr (.inr (xn_xa (hW a hw))))),
      fun r b nr hr i hi hrc ↦ (hregOk r b nr hr).call_apart hrt hSc hX hσ1 hrsp
        (G := BuilderWrites (reg m0 .rdi) np up ups (Builder.complete keccakF1600 64 (leavesSt st first xs) 0 first n))
        (fun a h ↦ xn_xa (hW a h)) hi (hrc.elim (fun h ↦ .inr (.inl h)) (fun h ↦ .inr (.inr h))), Kept.toRel
          hsv.2, hsv.1⟩,
    (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
    fun a h ↦ h.elim (fun h ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) eC_cov h))
      (fun h ↦ .inr (.inl h)), ?_⟩
  -- at `cC`
  rw [show gC [] [] [] (cU.envAt k g s0.data) st2.data = g from funext fun _ ↦ rfl]
  rw [← hst] at hB2 hfr
  refine pc_of_complete h hSc hrsp (by rw [hc]; exact hd) h24f hdf2 hsh hbl
    (by rw [hc]; exact hon.of_same hrt hleafS hk1 (once_off h) rfl) (fun a ha hm0 hno ↦ ?_) hfr hsv.2 hol1 hB2
  -- the nodes and the counters but the bytes `absorb` writes
  rw [hst] at hno
  refine (hleafS a (xa_off h (xn_xa ha))).trans (hkx a ha hm0 fun hin ↦ hno (.inl ?_))
  -- a leaf's slot is one of the written nodes'
  obtain ⟨hout, hnwO, -⟩ := out_facts h (n := n) (by rw [hpow]; exact Nat.two_pow_pos _) (leaves_fit h hcut hfn)
  have hnw' : (np + BitVec.ofNat 64 (32 * first)).toNat + 32 * n ≤ 2 ^ 64 := hnwO
  rw [inRange_iff hnwO, hout] at hin
  obtain ⟨q, hq, rfl⟩ := addr_of_range (b := np + BitVec.ofNat 64 (32 * first)) (a := a) (n := 32 * n)
    (by rw [hout]; omega)
    (by rw [hout]; omega)
  refine ⟨0, first + q / 32, by simp [hcut], Nat.zero_le _, by simp [Builder.width]; omega,
    hgrow 0 _ ((Builder.hashLeaves_written (π := keccakF1600) st first _).2 _ (by omega) (by rw [hlen]; omega)), ?_⟩
  rw [hcc, hcut, Nat.sub_self, Nat.zero_add]
  have e : np + BitVec.ofNat 64 (32 * first) + BitVec.ofNat 64 q =
      off np (32 * (first + q / 32)) + BitVec.ofNat 64 (q % 32) := by
    simp only [off]; rw [addr_add, addr_add]; congr 2; omega
  rw [e]
  exact ProverAsm.Runtime.inRange_add (Nat.mod_lt _ (by decide))

/-- **From the claimed block to `complete`'s entry in an uncut tree, confined**: each step within `Rd` and `Wr`, which
hold `blockRd` and `blockWr`, the machine gets to a stop or to `complete`'s entry, every return of `complete` in its
contract at `cC`. `LeafHash.leaf_hash_specIn_placed` gives `hleaf`. `HashedOk` is the premise of `cS_into`. -/
theorem cS_to_intoIn {rt' : Runtime} (hp : NativeRustcX64.Placed code k)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : HashedOk st first xs) (hcut : st.cut = 0)
    (hS : fsz ≤ S) {Sl Sc : Nat} (hb : rt'.budget ≤ Sl) (hleaf : LeafHash.LeafHashSpecIn Sl)
    (hSl : leafHashStack Sl + fsz ≤ S) (hSc : Sc + fsz ≤ S) {Rd Wr : BitVec 64 → Prop}
    (hRd : ∀ q, blockRd S m0 st np first xs q → Rd q) (hWr : ∀ q, blockWr S m0 st np first xs q → Wr q)
    {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cS
      (PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0 (rtRel σ0.own)) :
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ Keep.IntoAt Sc m0 st np up ups (fun s ↦ ∃ g',
      AtF k m0 fsz σ0 S (Xa m0 st np up ups fp) cC
        (PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
          (rtRel σ0.own)) s) s0 := by
  have hL : LiftL S m0 (step0In Host.exe rt' Rd Wr) := fun _ _ hs ↦ .inl (step1Acc_iff.mp
    (Kraken.Effects.AllAcc.mono (fun q hq ↦ hRd q (leadRd_block hq)) (fun q hq ↦ hWr q (.inl hq)) hs))
  refine (cS_walkR hL hp h hS hA).bindR fun s hs ↦ ?_
  rcases hs with hs | ⟨-, hm, hpc, hret⟩ | hs
  · exact .done _ (.inl hs)
  · obtain ⟨ha, hPc, -⟩ := leaf_call h hS hSl hA hm hcut
    obtain ⟨hW, hR⟩ := leaf_sets (apre_rt h) hSl hcut ha
    have hU := fun s2 ↦ cU_of_ret (s2 := s2) h hS hSl hA hm hcut hret
    obtain ⟨m1, pc⟩ := s
    replace hpc : pc = Kraken.label! leafHashSym := hpc
    subst hpc
    refine (leafHash_specR hleaf hb m1 ⟨hPc, fun q hq ↦ hRd q (hR q hq), fun q hq ↦ hWr q (hW q hq)⟩).bindR
      fun s2 h2 ↦ ?_
    obtain ⟨g', hA'⟩ := hU s2 h2
    exact (cU_intoR hL hp h hC hS hSc hA').monoR fun _ h ↦ .inr h
  · exact (hs.1 hcut).elim

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters

@[expose] public section

/-- **From the claimed block to `complete`'s first `lock xadd` in an uncut tree, confined** (`cS_to_xadd`): `absorb`
placed at `ka` and `complete` at `kq`, each step within `Rd` and `Wr`, which hold `segRd` and `segWr`, the machine gets
to a stop, to `absorb`'s epilogue `cC` after `complete` returned, or to the `lock xadd`, which it has not run. -/
theorem cS_to_xaddIn_uncut [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : AbsorbPreW rt S 4 σ0 st np up ups fp done first xs m0) (hC : Absorb.HashedOk st first xs)
    (hcut : st.cut = 0) (hS : Absorb.fsz ≤ S) {Sl Sc S0 : Nat} (hbl : rt'.budget ≤ Sl)
    (hleaf : LeafHash.LeafHashSpecIn Sl) (hSl : leafHashStack Sl + Absorb.fsz ≤ S) (hSc : Sc + Absorb.fsz ≤ S)
    (hb : rt'.budget ≤ S0) (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    {Rd Wr : BitVec 64 → Prop} (hRd : ∀ q, segRd S m0 st np up ups first xs q → Rd q)
    (hWr : ∀ q, segWr S m0 st np q → Wr q) {g : Nat → BitVec 64} {s0 : MachineState}
    (hA : AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cS
      (Absorb.PS rt S σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st fp done first xs) g s0
        (rtRel σ0.own)) :
    let Ret := fun s : MachineState ↦ ∃ g', AtF ka m0 Absorb.fsz σ0 S (Xa m0 st np up ups fp) Absorb.cC
      (Absorb.PC rt S 4 σ0 m0 (Xa m0 st np up ups fp) (Xn m0 st np up ups) st np up ups fp done first xs) g' s
        (rtRel σ0.own)
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨ Ret s ∨ AtXadd kq Sc S0 m0 np up ups Ret s) s0 := by
  intro Ret
  obtain ⟨-, -, -, hsh, hbk, -⟩ := hA.p
  refine (Absorb.cS_to_intoIn hpa h hC hcut hS hbl hleaf hSl hSc (fun q hq ↦ hRd q (.inr (.inr hq)))
    (fun q hq ↦ hWr q (blockWr_seg h hsh hbk hq)) hA).bindR fun s hs ↦ ?_
  rcases hs with hs | hs
  · exact .done _ (.inl hs)
  · exact into_to_xaddIn hpq (Absorb.apre_rt h) hSc hb hHM hS0 hRd hWr hs

end

#guard_axioms Absorb.cU_of_ret
#guard_axioms Absorb.cU_intoR
#guard_axioms Absorb.cS_to_intoIn
#guard_axioms cS_to_xaddIn_uncut

end ProverAsm.Commit.X64.Keep
