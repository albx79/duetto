```mermaid
flowchart TD
    A[Parsed file] --> B[Resolve names, expand aliases]
    B --> I[Check initialization order, SPEC section 3.5]
    I --> C[Elaborate specs, section 5]
    C --> D[Usage types]
    D --> E[Extract signatures, section 6]
    E --> F[Signature environment]
    F --> G[Re-type specs, section 7.4]
    G --> H[Infer locals, check fields, section 7]
```
