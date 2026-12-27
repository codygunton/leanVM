module

public import ProverAsm.Commit.X64.Absorb.CodePlaced
public import ProverAsm.Witness.SeqHost
import ProverAsm.Heavy

/-!
# A host that has `absorb`'s code

`absorbCode_placed`: a host exists on which `CodePlaced absorbCode` holds, so that premise is not vacuous. The host is
these ten functions one after the other. It is made up: nothing here speaks of a linked file.
-/

namespace ProverAsm.Witness.AbsorbCode

open NativeRustcX64 ProverAsm.Witness.SeqHost ProverAsm.Commit.X64.Absorb

@[expose] public section

def sMerkleBuilderAbsorb : Label :=
  "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2_13MerkleBuilder6absorb"

def pMerkleBuilderAbsorb : Label :=
  ".LMerkleBuilderAbsorb"

theorem okMerkleBuilderAbsorb :
    fnOk sMerkleBuilderAbsorb
      pMerkleBuilderAbsorb 59 1356
      ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code = true := by
  decide +kernel

def fMerkleBuilderAbsorb : Fn :=
  ⟨sMerkleBuilderAbsorb,
    pMerkleBuilderAbsorb, 59, 1356, _,
    okMerkleBuilderAbsorb⟩

def sMerkleProgressClosure0 : Label :=
  "_RINvMNtNtCs8ZKwes1zzDd_3std4sync9once_lockINtB3_8OnceLockINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSIN\
      tNtNtCskADBYZwJmSU_4core4sync6atomic6AtomicbEEE10initializeNCINvB2_11get_or_initNCNvMs0_NtCs1Q7I\
      9Pn6ABD_14pcs_x86v3clmul6merkleNtB2V_8Progress5claim0E0zEB2X_"

def pMerkleProgressClosure0 : Label :=
  ".LMerkleProgressClosure0"

theorem okMerkleProgressClosure0 :
    fnOk sMerkleProgressClosure0
      pMerkleProgressClosure0 3 140
      ProverX64V3Clmul.Commit.MerkleProgressClosure0.code = true := by
  decide +kernel

def fMerkleProgressClosure0 : Fn :=
  ⟨sMerkleProgressClosure0,
    pMerkleProgressClosure0, 3, 140, _,
    okMerkleProgressClosure0⟩

def sMerkleProgressClosure02 : Label :=
  "_RNCINvMs0_NtNtCs8ZKwes1zzDd_3std4sync4onceNtB8_4Once15call_once_forceNCINvMNtBa_9once_lockINtB1\
      b_8OnceLockINtNtCsgFX3jaOk65H_5alloc5boxed3BoxSINtNtNtCskADBYZwJmSU_4core4sync6atomic6AtomicbEEE\
      10initializeNCINvB1a_11get_or_initNCNvMs0_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB3J_8Progress\
      5claim0E0zE0E0B3L_"

def pMerkleProgressClosure02 : Label :=
  ".LMerkleProgressClosure02"

theorem okMerkleProgressClosure02 :
    fnOk sMerkleProgressClosure02
      pMerkleProgressClosure02 5 208
      ProverX64V3Clmul.Commit.MerkleProgressClosure02.code = true := by
  decide +kernel

def fMerkleProgressClosure02 : Fn :=
  ⟨sMerkleProgressClosure02,
    pMerkleProgressClosure02, 5, 208, _,
    okMerkleProgressClosure02⟩

def sLeafHasherHash : Label :=
  "_RNvMs2_NtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB5_10LeafHasher4hash"

def pLeafHasherHash : Label :=
  ".LLeafHasherHash"

theorem okLeafHasherHash :
    fnOk sLeafHasherHash
      pLeafHasherHash 59 1296
      ProverX64V3Clmul.Commit.LeafHasherHash.code = true := by
  decide +kernel

def fLeafHasherHash : Fn :=
  ⟨sLeafHasherHash,
    pLeafHasherHash, 59, 1296, _,
    okLeafHasherHash⟩

def sLanesHashManyFromStateUninit : Label :=
  "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes27hash_many_from_state_uninit"

def pLanesHashManyFromStateUninit : Label :=
  ".LLanesHashManyFromStateUninit"

theorem okLanesHashManyFromStateUninit :
    fnOk sLanesHashManyFromStateUninit
      pLanesHashManyFromStateUninit 118 8284
      ProverX64V3Clmul.Keccak.LanesHashManyFromStateUninit.code = true := by
  decide +kernel

def fLanesHashManyFromStateUninit : Fn :=
  ⟨sLanesHashManyFromStateUninit,
    pLanesHashManyFromStateUninit, 118, 8284, _,
    okLanesHashManyFromStateUninit⟩

def sKeccak256KeccakF : Label :=
  "_RNvCs98BHyqgxN8V_20keccak256_x86v3clmul8keccak_f"

def pKeccak256KeccakF : Label :=
  ".LKeccak256KeccakF"

theorem okKeccak256KeccakF :
    fnOk sKeccak256KeccakF
      pKeccak256KeccakF 2 2004
      ProverX64V3Clmul.Keccak.Keccak256KeccakF.code = true := by
  decide +kernel

def fKeccak256KeccakF : Fn :=
  ⟨sKeccak256KeccakF,
    pKeccak256KeccakF, 2, 2004, _,
    okKeccak256KeccakF⟩

def sMerkleBuilderComplete : Label :=
  "_RNvMNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul6merkleNtB2_13MerkleBuilder8complete"

def pMerkleBuilderComplete : Label :=
  ".LMerkleBuilderComplete"

theorem okMerkleBuilderComplete :
    fnOk sMerkleBuilderComplete
      pMerkleBuilderComplete 34 832
      ProverX64V3Clmul.Commit.MerkleBuilderComplete.code = true := by
  decide +kernel

def fMerkleBuilderComplete : Fn :=
  ⟨sMerkleBuilderComplete,
    pMerkleBuilderComplete, 34, 832, _,
    okMerkleBuilderComplete⟩

def sLanesFirstNonce : Label :=
  "_RNvNtCs98BHyqgxN8V_20keccak256_x86v3clmul5lanes11first_nonce"

def pLanesFirstNonce : Label :=
  ".LLanesFirstNonce"

theorem okLanesFirstNonce :
    fnOk sLanesFirstNonce
      pLanesFirstNonce 20 3796
      ProverX64V3Clmul.Keccak.LanesFirstNonce.code = true := by
  decide +kernel

def fLanesFirstNonce : Fn :=
  ⟨sLanesFirstNonce,
    pLanesFirstNonce, 20, 3796, _,
    okLanesFirstNonce⟩

def sClosure0Closure0 : Label :=
  "_RNCNCNvNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul4whir14commit_keeping00B7_"

def pClosure0Closure0 : Label :=
  ".LWhirClosure0Closure0"

theorem okClosure0Closure0 :
    fnOk sClosure0Closure0
      pClosure0Closure0 1 76
      ProverX64V3Clmul.Whir.Closure0Closure0.code = true := by
  decide +kernel

def fClosure0Closure0 : Fn :=
  ⟨sClosure0Closure0,
    pClosure0Closure0, 1, 76, _,
    okClosure0Closure0⟩

def sOnceCall : Label :=
  "_RNvMs0_NtNtNtNtCs8ZKwes1zzDd_3std3sys4sync4once5futexNtB5_4Once4call"

def pOnceCall : Label :=
  ".LOnceCall"

theorem okOnceCall :
    fnOk sOnceCall
      pOnceCall 65 404
      ProverX64V3Clmul.Isa.OnceCall.code = true := by
  decide +kernel

def fOnceCall : Fn :=
  ⟨sOnceCall,
    pOnceCall, 65, 404, _,
    okOnceCall⟩

/-- The ten functions, in the order of `absorbCode`. -/
def fns : List Fn :=
  [fMerkleBuilderAbsorb, fMerkleProgressClosure0, fMerkleProgressClosure02, fLeafHasherHash,
    fLanesHashManyFromStateUninit, fKeccak256KeccakF, fMerkleBuilderComplete, fLanesFirstNonce, fClosure0Closure0,
    fOnceCall]

theorem fns_size : (fns.map (·.size)).sum < 2 ^ 64 := by decide +kernel

theorem fns_own : (fns.flatMap (·.own)).Nodup := by decide +kernel

/-- **`absorb`'s code is placed on this host.** -/
theorem absorbCode_placed : @CodePlaced (fnHost fns fns_size) absorbCode := by
  intro F hF
  have hF : F ∈ fns.map (·.code) := hF
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hF
  exact fns_placed fns_size fns_own hf

end

#guard_axioms absorbCode_placed

end ProverAsm.Witness.AbsorbCode
