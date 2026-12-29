module

public import ProverAsm.Bus.X64.LayoutTables.Recs.Malloc
import Elf.X64.Sym.Cfg.RtPost

/-!
# A frame's records: `free`

A call of `free(p)` from a cut with the facts `Held`, `p` the base of a block the code is filling (region `rb` of the
cut, `n` bytes): the runtime takes the block back, the blocks the code is filling the others, named by the ghosts
after the call (`padF`, `held_free`). The cut
it returns to has none of the block's bytes among its regions.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Recs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Model.Layout.Verifier ProverAsm.Bus.X64.LayoutTables.Term
open ProverAsm.Bus.X64.LayoutTables.Tables (GRecs GAt GShape PadOk coveredP live_pairwise apart_ne safe_live Safe)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr F N : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **`free(p)` from a cut `A` to `B`**, `p` the base of region `rb` of `A`, the block `(p, n)` the code was filling:
the facts at `B` with the other blocks. `B` keeps `A`'s regions but `rb`'s (`hok`'s `p0` regions, inherited). -/
theorem held_free (hfree : FreeSpec rt Sr) (hC : Ctx F S [] σ0 m0) (hSr : Sr + F ≤ S) {A B : Cut2} {p0 : Nat}
    (hBl : B.rs.length ≤ p0) (hBal : B.aliases = [])
    {P0 : (Nat → BitVec 64) → MachineData → Prop} {P : (Nat → BitVec 64) → Prop} {r : GRecs}
    {pad : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) A P0 g st (rtRel σ0.own)) (hstd : RegsOk F N σ0 S m0 A g)
    {Sy : SState} {st1 : MachineState} (hm : Match (A.envAt k g st.data) Sy st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" B.i)) (hF : Held rt σ0 m0 F P r pad g st1.data)
    (hbl : ∀ s, GAt r st1.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s → BlkIn N A g (pad ++ s.blocks r))
    {rb n : Nat} {b : BitVec 64} (hrb : (A.regions g)[rb]? = some (b, n)) (hbp : (b, n) ∈ pad)
    (hrdi : reg st1.data .rdi = b)
    {σs : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σs [] [] A B p0 Sy lim [(rb, 0, n)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(rb, 0, n)]).all (coveredP σs (exOf [] []) A B N) = true)
    (hrsp : Sy.reg .rsp = some (.ptr 0 0)) (hrec2 : RecsIn F r)
    (hbd : ∀ d2, ∀ q ∈ B.bounds, (q.1.eval (B.envAt k (gC σs [] [] (A.envAt k g st.data) d2) d2)).toNat < q.2)
    {Q : (Nat → BitVec 64) → Prop} (hQ : ∀ d2, Q (gC σs [] [] (A.envAt k g st.data) d2))
    {padF : (Nat → BitVec 64) → List (BitVec 64 × Nat)}
    (hpadF : ∀ d2, padF (gC σs [] [] (A.envAt k g st.data) d2) = pad.erase (b, n)) :
    Eventually (step1 Host.exe)
      (fun st2 => ∃ g', At2 k m0 F (Out F [] σ0 S m0) (Hp σ0 m0) B
        (fun g' d => Held rt σ0 m0 F Q r (padF g') g' d) g' st2 (rtRel σ0.own)) st1 := by
  obtain ⟨hdf, -, hpk, σ, s, hrt, hperm, hnb, hat⟩ := hF
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp1 : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hL : (b, n) ∈ pad ++ s.blocks r := List.mem_append_left _ hbp
  have hlive : (b, n) ∈ σ.live := hperm.mem_iff.mpr (List.mem_append_left _ hL)
  have hnbB := hnb _ hL
  have hpw := live_pairwise hrt hperm
  have hnw : ∀ x ∈ pad ++ s.blocks r, NoWrap x.1 x.2 := fun x hx => (hnb x hx).2.1
  have hb0 : b ≠ 0 := (hpk _ hbp).1
  -- the other blocks
  have hsplit : (pad ++ s.blocks r).Perm ((b, n) :: (pad.erase (b, n) ++ s.blocks r)) :=
    ((List.perm_cons_erase hbp).append_right _)
  have hpw' : ((b, n) :: (pad.erase (b, n) ++ s.blocks r)).Pairwise fun x y => Apart x.1 x.2 y.1 y.2 :=
    (hsplit.pairwise_iff fun {a c} h => by unfold Apart at h ⊢; omega).mp hpw
  have hnwB : ∀ x ∈ (b, n) :: (pad.erase (b, n) ++ s.blocks r), NoWrap x.1 x.2 :=
    fun x hx => hnw x (hsplit.mem_iff.mpr hx)
  have hother : ∀ {a}, InRange b n a → ¬InRegions (pad.erase (b, n) ++ s.blocks r) a :=
    fun h => Tables.not_in_rest (y := (b, n)) hpw' hnwB h
  refine Eventually.mono (At2.call hA hm hpc (hfree σ n)
    ⟨⟨callee_rtPre_rt hC hSr hrsp1 hk0 hrt, .inr ⟨by rw [hrdi]; exact hlive, by rw [hrdi]; exact hnbB.1,
      by rw [hrdi]; exact hnbB.2.1⟩⟩, hdf⟩ rfl
    (σ := σs) (res := []) (resM := []) (p := p0) (lim := lim) (clim := [(rb, 0, n)])
    (cp := []) (Rc := fun a => σ.own a ∨ scratch st1.data Sr a ∨ (st1.data.dmem.get? a).isNone ∨ False)
    (H' := Hp σ0 m0) (P' := fun g' d => Held rt σ0 m0 F Q r (padF g') g' d) hok ?_) fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨σ', hpost'⟩, hdf2⟩
  rw [hrdi] at hpost'
  have hhk : HoleKept st1.data st2.data := hpost'.2
  obtain ⟨hpost, hl2⟩ : RtPost rt Sr σ σ' (InRange b n) st1.data st2.data ∧ σ'.live = σ.live.erase (b, n) := by
    rcases hpost' with ⟨h0, -⟩ | ⟨-, h⟩
    · exact absurd h0 hb0
    · exact h
  have hown2 : ∀ x ∈ pad.erase (b, n) ++ s.blocks r, ∀ i < x.2, ¬σ'.own (x.1 + BitVec.ofNat 64 i) := by
    intro x hx i hi ho
    have hxb := (hnb x (hsplit.mem_iff.mpr (List.mem_cons_of_mem _ hx)))
    rcases hpost.2.2.2.2.1 _ ho with h | h | h
    · exact (hxb.2.2 i hi).2 h
    · have := hxb.1 i hi
      rw [Option.isNone_iff_eq_none.mp h] at this
      cases this
    · exact hother h ⟨x, hx, (inRange_iff hxb.2.1).mpr (range_of_addr hxb.2.1 hi)⟩
  have hrt2 : RtOk rt σ0 m0 σ' st2.data := by
    refine ⟨hpost.rtAt, fun a h => ?_, hrt.hole.trans hhk,
    hpost.threads.1.trans hrt.threads.1, hpost.threads.2.trans hrt.threads.2⟩
    rcases hpost.2.2.2.2.1 a h with h' | h' | h'
    · exact hrt.2 a h'
    · exact .inr (unm_of_kept hk0 h')
    · have hin := (inRange_iff hnbB.2.1).mp h'
      obtain ⟨i, hi, rfl⟩ := addr_of_range hin.1 hin.2
      exact (hnbB.2.2 i hi).1
  -- memory of the records and the other blocks: kept
  have hag : Agree st1.data.dmem st2.data.dmem (pad.erase (b, n) ++ s.blocks r) := fun a ha => hpost.2.2.2.1 a fun h => by
    obtain ⟨x, hx, hxa⟩ := ha
    have hxL : x ∈ pad ++ s.blocks r := hsplit.mem_iff.mpr (List.mem_cons_of_mem _ hx)
    have hxb := newBlk_byte hC hnb ⟨x, hxL, hxa⟩
    rcases h with h | h | h | h
    · exact hxb.2.1 h
    · exact hxb.2.2.1 (callee_out hC hSr hrsp1 h).2.2
    · exact hother h ⟨x, hx, hxa⟩
    · rw [Option.isNone_iff_eq_none.mp h] at hxb
      exact absurd hxb.2.2.2 (by simp)
  have hat2 : GAt r st2.data.dmem (rspOf m0 - BitVec.ofNat 64 F) s :=
    hat.move (hag.mono fun x hx => List.mem_append_right _ hx) fun q hq i hi => hpost.2.2.2.1 _ fun h => by
      have hj' : q.1 + i < F + 8 := by have := hrec2 q hq; omega
      have ha : off (rspOf m0 - BitVec.ofNat 64 F) q.1 + BitVec.ofNat 64 i =
          rspOf m0 - BitVec.ofNat 64 F + BitVec.ofNat 64 (q.1 + i) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [ha] at h
      have hfb := frame_byte hC hj'
      rcases h with h | h | h | h
      · exact frame_not_own hC hrt (frame_in hC hj').1 (frame_in hC hj').2 h
      · exact frame_scratch hC hSr hrsp1 hj' h
      · have hin := (inRange_iff hnbB.2.1).mp h
        obtain ⟨i', hi', he⟩ := addr_of_range hin.1 hin.2
        exact hfb.2.2.2.1 (he ▸ (hnbB.2.2 i' hi').1)
      · have := hk0 _ hfb.1
        rw [Option.isNone_iff_eq_none.mp h] at this
        cases this
  have hb' : (A.envAt k g st.data).regions[rb]? = some (b, n) := hrb
  have hGc : ∀ a, InRange b n a → InLim (A.envAt k g st.data) [(rb, 0, n)] a := fun a h => by
    have hin : b.toNat ≤ a.toNat ∧ a.toNat < b.toNat + n := (inRange_iff hnbB.2.1).mp h
    exact ⟨_, List.mem_singleton_self _, b, n, hb', by simp only; omega, by simp only; omega⟩
  obtain ⟨hce, hfr, hal', hbd', hcov⟩ := held_after hC hSr hBl hBal hA hstd hk1 hrsp1 hrt hpost
    (L := pad ++ s.blocks r) hnb (hbl s hat) (X := fun _ => False) (fun _ h => h.elim)
    (fun _ _ _ _ _ _ h => h) (fun a h => .inl (hGc a h)) hcv (hbd st2.data)
  refine ⟨hce, (fun c hc => by cases hc), hfr, hal', hbd', hcov, ?_⟩
  show Held rt σ0 m0 F Q r (padF _) _ st2.data
  rw [hpadF st2.data]
  refine ⟨hdf2, hQ st2.data, fun x hx => hpk x (List.mem_of_mem_erase hx), σ', s, hrt2, ?_, fun x hx => ?_, hat2⟩
  · rw [hl2]
    have h1 := (hperm.trans ((hsplit.append_right σ0.live))).erase (b, n)
    simpa only [List.cons_append, List.erase_cons_head] using h1
  · have hxb := hnb x (hsplit.mem_iff.mpr (List.mem_cons_of_mem _ hx))
    exact ⟨fun i hi => hpost.1.2 _ (hxb.1 i hi), hxb.2.1, fun i hi => ⟨(hxb.2.2 i hi).1, hown2 x hx i hi⟩⟩

end

end

end ProverAsm.Bus.X64.LayoutTables.Recs
